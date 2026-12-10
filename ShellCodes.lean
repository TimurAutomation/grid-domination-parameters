import ShellInverse
namespace TruncatedSquare.Proof.Shell
open TruncatedSquare.Geometry TruncatedSquare.Proof.Metric

abbrev Code := Bool × Bool × Bool × Port

def signed (s : Bool) (x : Int) : Int := if s then x else -x

theorem signed_mag (s : Bool) (x : Int) (h : 0<x) : mag (signed s x)=x := by
  cases s <;> simp [signed,mag,le_of_lt h,not_le_of_gt h] <;> omega

theorem signed_sign (s : Bool) (x : Int) (h : 0<x) :
    decide (0≤signed s x)=s := by cases s <;> simp [signed,le_of_lt h,not_le_of_gt h] <;> omega

theorem signed_decode (x : Int) : signed (decide (0≤x)) (mag x)=x := by
  unfold signed mag
  by_cases h : 0≤x <;> simp [h]

def majorPort (c : Code) : Port :=
  if c.1 then (if c.2.1 then .E else .W) else (if c.2.2.1 then .N else .S)

def fee (c : Code) : Int := cost .N (majorPort c)+cost (opposite (majorPort c)) c.2.2.2

theorem fee_bounds (c : Code) : 0≤fee c ∧ fee c≤4 := by
  unfold fee
  have h1 := cost_nonneg .N (majorPort c)
  have h2 := cost_nonneg (opposite (majorPort c)) c.2.2.2
  have h3 := cost_upper .N (majorPort c)
  have h4 := cost_upper (opposite (majorPort c)) c.2.2.2
  omega

def gap (k : Int) (c : Code) : Int := (3*(k+2-fee c)-1)%4+1
def minor (k : Int) (c : Code) : Int := (k+2-fee c-3*gap k c)/4

theorem gap_minor (k : Int) (c : Code) (hk : 18≤k) :
    1≤gap k c ∧ gap k c≤4 ∧ 0<minor k c ∧
    3*gap k c+4*minor k c-2+fee c=k := by
  have hf := fee_bounds c
  unfold minor gap
  omega

theorem gap_minor_unique (k : Int) (c : Code) (g b : Int)
    (hg : 1≤g) (hg' : g≤4) (he : 3*g+4*b-2+fee c=k) :
    g=gap k c ∧ b=minor k c := by
  unfold minor gap
  omega

def decode (v : V) : Code :=
  (decide (mag v.y<mag v.x),decide (0≤v.x),decide (0≤v.y),v.a)

def encode (c : Code) (g b : Int) : V :=
  ⟨signed c.2.1 (if c.1 then b+g else b),
   signed c.2.2.1 (if c.1 then b else b+g),c.2.2.2⟩

theorem encode_mag (c : Code) (g b : Int) (hg : 0<g) (hb : 0<b) :
    mag (encode c g b).x=(if c.1 then b+g else b) ∧
    mag (encode c g b).y=(if c.1 then b else b+g) := by
  unfold encode
  constructor <;> apply signed_mag <;> split_ifs <;> omega

theorem decode_encode (c : Code) (g b : Int) (hg : 0<g) (hb : 0<b) :
    decode (encode c g b)=c := by
  obtain ⟨i,e,f,a⟩ := c
  have h := encode_mag (i,e,f,a) g b hg hb
  have hp : 0<b+g := by omega
  cases i <;> simp [decode,encode,signed_mag,signed_sign,hb,hp,show ¬b+g<b by omega,show b<b+g by omega] <;> omega

theorem encode_distance (c : Code) (g b : Int) (hg : 0<g) (hb : 0<b) :
    D (encode c g b)=3*g+4*b-2+fee c := by
  obtain ⟨i,e,f,a⟩ := c
  have hp : 0<b+g := by omega
  have h := encode_mag (i,e,f,a) g b hg hb
  have hneg : ¬0≤ -b := by omega
  have hneg' : ¬0≤ -(b+g) := by omega
  have hbg : b<b+g := by omega
  have hgb : ¬b+g<b := by omega
  cases i <;> cases e <;> cases f <;>
    simp [D,encode,signed,mag,horizontal,vertical,majorPort,fee,
      le_of_lt hb,le_of_lt hp,not_le_of_gt hb,not_le_of_gt hp,hneg,hneg',hbg,hgb,show ¬b≤-g by omega,
      show b≠0 by omega,show b+g≠0 by omega] <;> omega

theorem encode_residual (c : Code) (g b : Int) (hg : 1≤g) (hg' : g≤4) (hb : 0<b) :
    residual (encode c g b) := by
  obtain ⟨i,e,f,a⟩ := c
  obtain ⟨hx,hy⟩ := encode_mag (i,e,f,a) g b (by omega) hb
  unfold residual
  rw [hx,hy]
  cases i <;> simp <;> omega

def make (k : Int) (c : Code) : V := encode c (gap k c) (minor k c)

theorem make_spec (k : Int) (c : Code) (hk : 18≤k) :
    residual (make k c) ∧ D (make k c)=k ∧ decode (make k c)=c := by
  obtain ⟨hg,hg',hb,he⟩ := gap_minor k c hk
  exact ⟨encode_residual c _ _ hg hg' hb,
    (encode_distance c _ _ (by omega) hb).trans he,decode_encode c _ _ (by omega) hb⟩

theorem residual_encode (v : V) (h : residual v) :
    ∃ g b : Int, 1≤g ∧ g≤4 ∧ 0<b ∧ encode (decode v) g b=v := by
  rcases v with ⟨x,y,a⟩
  change 0<mag x ∧ 0<mag y ∧
    ((mag y<mag x ∧ mag x≤mag y+4) ∨ (mag x<mag y ∧ mag y≤mag x+4)) at h
  obtain ⟨hx,hy,h⟩ := h
  rcases h with ⟨hxy,h4⟩|⟨hyx,h4⟩
  · refine ⟨mag x-mag y,mag y,by omega,by omega,hy,?_⟩
    simp only [decode,encode,hxy,decide_true,ite_true,ite_false]
    have he : mag y+(mag x-mag y)=mag x := by omega
    simp [he,signed_decode]
  · have hxy : ¬mag y<mag x := by omega
    refine ⟨mag y-mag x,mag x,by omega,by omega,hx,?_⟩
    simp only [decode,encode,hxy,decide_false,ite_false]
    have he : mag x+(mag y-mag x)=mag y := by omega
    simp [he,signed_decode]

theorem make_decode (k : Int) (v : V) (h : residual v) (hd : D v=k) :
    make k (decode v)=v := by
  obtain ⟨g,b,hg,hg',hb,he⟩ := residual_encode v h
  have hf := encode_distance (decode v) g b (by omega) hb
  rw [he,hd] at hf
  obtain ⟨h1,h2⟩ := gap_minor_unique k (decode v) g b hg hg' hf.symm
  unfold make
  rw [←h1,←h2,he]

end TruncatedSquare.Proof.Shell
#print axioms TruncatedSquare.Proof.Shell.make_spec
#print axioms TruncatedSquare.Proof.Shell.make_decode
