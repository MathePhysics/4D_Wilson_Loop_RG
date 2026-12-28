module

public import CoreLean.LP4b
public import CoreLean.CubeBase
public import CoreLean.BGC1
public import CoreLean.HoloOsgood5
public import CoreLean.LAChartTransport
public import CoreLean.LACubeChartConfig
public import CoreLean.LACubeScaleSites
public import CoreLean.LACubeTQTransport
public import CoreLean.LAFieldNear
public import CoreLean.LAFieldConfig
public import CoreLean.LAIVReal
public import CoreLean.LAKActionSum
public import CoreLean.LAKDirectFull
public import CoreLean.LAScaleSmall
public import CoreLean.LASmallFamily
public import CoreLean.LAStepTerms
public import CoreLean.ParameterContinuity
public import CoreLean.LACritQuad
public import CoreLean.GridDG36
public import CoreLean.LACubeScale2
public import CoreLean.LACube0Map
public import CoreLean.LASrcTransport

@[expose] public section

/-! # The geometry of a cube of the step under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the geometric hypotheses of the transports at
the level of a cube `□` of the step `𝒢_n` (`cubeH_map`, `B_map`), for a cube whose box of the radius `12L^{m_M+n}`
about the fine site `z` of its point `sk` lies in `X̂` (`deep_of_F3`) and its image cube `□'` (`imgIdx`).
* The corner `x₀ = x_□ − 6P(1, 1, 1, 1)`, `P = L^{m_M+n}`, is `z` shifted by `(P + 1)/2 − 6P` in every direction
  (`baseSite_eq_ofs`, `cubeCorner_eq_ofs`), so `τ(x₀) = x₀'` (`cubeCorner_map`).
* The fine sites of `□'₀` are the images of those of `□₀`, which lie in `X̂` (`cube0_map`, from `fineSet_cube0_map`).
* The sites of `□₀` are the points `x₀ + m`, `m_ν + 1 ≤ 12P` (`cube0_hcube`), and the box of the side `12P` from the
  corner lies in `X̂` (`cube0_boxK`).
* The sizes: the tori have more than `60P` sites (`sixtyP_lt`, from `10L^{m_M} < L^{m_𝕋}`).
* `baseSite_eq_ofs`, `cubeCorner_eq_ofs`, `sixtyP_lt`, `cubeCorner_map`, `cube0_map`, `cube0_hcube`, `cube0_boxK`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **The base site `x_□` is the fine site of `sk` shifted by `(P + 1)/2`**, `P = L^{m_M+n}`. -/
lemma baseSite_eq_ofs (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (hN : 2 * (S.L ^ (S.mM + n) + 1) < SequenceAverages.N0 S) :
    baseSite S n k = ofs (crd S 0 (kPt S n k)) (fun _ => (((S.L ^ (S.mM + n) + 1) / 2 : ℕ) : ℤ)) := by
  obtain ⟨r, hr⟩ : Odd (S.L ^ (S.mM + n)) := S.L_odd.pow
  have hc : (S.L ^ (S.mM + n) + 1) / 2 = r + 1 := by omega
  have hz : S.ef (crd S 0 (kPt S n k)) = kPt S n k := by
    have hkL := kPt_lat S n k
    rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
    exact ef_crd_of_lat S hkL
  have hw : ∀ i, 2 * |(fun _ : Fin 4 => (((S.L ^ (S.mM + n) + 1) / 2 : ℕ) : ℤ)) i| <
      (SequenceAverages.N0 S : ℤ) := fun i => by
    rw [abs_of_nonneg (Int.natCast_nonneg _), hc]
    have : 2 * (r + 1) < SequenceAverages.N0 S := by omega
    exact_mod_cast this
  have e : stepSide S n / 2 + SequenceAverages.a0 S / 2 =
      ((((S.L ^ (S.mM + n) + 1) / 2 : ℕ) : ℤ) : ℝ) * SequenceAverages.a0 S := by
    rw [CoreLean.RetainedSmallField.stepSide_eq, hc, hr]
    push_cast
    ring
  refine ef_inj ?_
  funext ν
  have h1 := ef_baseSite S n k ν
  have h2 := ef_ofs S (crd S 0 (kPt S n k)) _ hw ν
  rw [cornerPt_eq_offset] at h1
  rw [h1, h2, hz, add_assoc, ← AddCircle.coe_add, e]

/-- **The corner `x₀` of the box of `□₀` is the fine site of `sk` shifted by `(P + 1)/2 − 6P`.** -/
lemma cubeCorner_eq_ofs (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (hN : 2 * (S.L ^ (S.mM + n) + 1) < SequenceAverages.N0 S) :
    cubeCorner S n k = ofs (crd S 0 (kPt S n k))
      (fun _ => (((S.L ^ (S.mM + n) + 1) / 2 : ℕ) : ℤ) - ((6 * S.L ^ (S.mM + n) : ℕ) : ℤ)) := by
  have hb := baseSite_eq_ofs S n k hN
  funext ν
  have hν := congrFun hb ν
  unfold cubeCorner
  rw [hν]
  unfold ofs
  simp only [Pi.add_apply]
  push_cast
  ring

/-- **A torus has more than `60P` sites**, `P = L^{m_M+n}`, from `10L^{m_M} < L^{m_𝕋}` and `n + 1 ≤ k`. -/
lemma sixtyP_lt_N0 (S : SeqDom) {n : ℕ} (hk : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) :
    60 * S.L ^ (S.mM + n) < SequenceAverages.N0 S := by
  have hL3 : 3 ≤ S.L := S.three_le_L
  have hN : SequenceAverages.N0 S = 2 * (S.L ^ S.mT * S.L ^ S.k) := by
    rw [SequenceAverages.N0_eq S, ← pow_add]
  have hLk : S.L ^ (n + 1) ≤ S.L ^ S.k := Nat.pow_le_pow_right (by omega) hk
  have h1 : 10 * (S.L ^ S.mM * S.L ^ S.k) + S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := by
    have h := Nat.mul_le_mul_right (S.L ^ S.k) (Nat.succ_le_of_lt h10)
    rw [Nat.succ_mul, Nat.mul_assoc] at h
    exact h
  have h2 : S.L ^ (S.mM + n) * S.L ≤ S.L ^ S.mM * S.L ^ S.k := by
    have h := Nat.mul_le_mul_left (S.L ^ S.mM) hLk
    rw [← pow_add, ← Nat.add_assoc, pow_succ] at h
    exact h
  have h4 : S.L ^ (S.mM + n) * 3 ≤ S.L ^ (S.mM + n) * S.L := Nat.mul_le_mul_left _ hL3
  have hB1 : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.Lpos
  rw [hN]
  generalize S.L ^ S.mT * S.L ^ S.k = CB at h1 ⊢
  generalize S.L ^ S.mM * S.L ^ S.k = AB at h1 h2
  generalize S.L ^ (S.mM + n) * S.L = PL at h2 h4
  omega

namespace WGrid

variable {G : WGrid}

/-- The tori of the grid have more than `60P` sites. -/
lemma sixtyP_lt (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) :
    60 * G.S.L ^ (G.S.mM + G.n) < SequenceAverages.N0 G.T :=
  sixtyP_lt_N0 G.S G.hjk h10

/-- The same in the second setting. -/
lemma sixtyP_lt' (hmM : G.S'.mM = G.S.mM) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) :
    60 * G.S.L ^ (G.S.mM + G.n) < SequenceAverages.N0 G.T' := by
  have hk : G.n + 1 ≤ G.S'.k := by have := G.hjk; rw [G.hk]; exact this
  have h := sixtyP_lt_N0 G.S' hk h10'
  rw [show G.S'.L = G.S.L from G.hL, hmM] at h
  exact h

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)

include hmM hvd hdN hdN' h10 h10' in
/-- **The corner of the image cube is the image of the corner** (see the module documentation). -/
theorem cubeCorner_map (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) :
    cubeCorner G.S G.n k ∈ G.X ∧
      G.τ.map (cubeCorner G.S G.n k) = cubeCorner G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have h60 := sixtyP_lt h10
  have h60' := sixtyP_lt' hmM h10'
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ G.S.Lpos
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hPP : G.S'.L ^ (G.S'.mM + G.n) = P := by rw [hP, G.hL, hmM]
  set w₀ : Fin 4 → ℤ := fun _ => (((P + 1) / 2 : ℕ) : ℤ) - ((6 * P : ℕ) : ℤ) with hw₀
  have hw₀b : ∀ ν, |w₀ ν| ≤ 12 * (P : ℤ) := fun ν => by
    have h1 : (((P + 1) / 2 : ℕ) : ℤ) ≤ (P : ℤ) := by exact_mod_cast (show (P + 1) / 2 ≤ P by omega)
    have h0 : (0 : ℤ) ≤ (((P + 1) / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
    have e6 : ((6 * P : ℕ) : ℤ) = 6 * (P : ℤ) := by push_cast; ring
    have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
    simp only [hw₀]
    rw [abs_le, e6]
    constructor <;> linarith only [h1, h0, hP0]
  have hw₀N : ∀ ν, 2 * |w₀ ν| < (SequenceAverages.N0 G.T : ℤ) := fun ν => by
    have := hw₀b ν
    have h : (60 * P : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast h60
    linarith only [this, h]
  have hw₀N' : ∀ ν, 2 * |w₀ ν| < (SequenceAverages.N0 G.T' : ℤ) := fun ν => by
    have := hw₀b ν
    have h : (60 * P : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast h60'
    linarith only [this, h]
  have hc : cubeCorner G.S G.n k = ofs (crd G.T 0 (kPt G.S G.n k)) w₀ :=
    cubeCorner_eq_ofs G.S G.n k (by show 2 * (P + 1) < SequenceAverages.N0 G.T; omega)
  have hc' : cubeCorner G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) =
      ofs (crd G.S' 0 (kPt G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) w₀ := by
    rw [cubeCorner_eq_ofs G.S' G.n _ (by rw [hPP]; show 2 * (P + 1) < SequenceAverages.N0 G.T'; omega), hPP]
  have hX : cubeCorner G.S G.n k ∈ G.X := by rw [hc]; exact hd w₀ hw₀b
  refine ⟨hX, ?_⟩
  have hz' : G.T'.ef (G.τ.map (crd G.T 0 (kPt G.S G.n k))) = kPt G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) :=
    (kPt_imgIdx hmM hvd hdN hdN' hmk' k hkX).symm
  rw [hc, hc', G.τ.map_ofs hkX (hd w₀ hw₀b) hw₀N hw₀N', ← hz', show w₀ ∘ G.τ.σ.symm = w₀ from rfl]
  exact congrArg (fun y => ofs y w₀) (crd_ef0 (S := G.T') _).symm

/-- **A fine site of `□₀` is within `7P` fine steps of `z` in every coordinate.** -/
lemma cube0_near (k : Fin 4 → Fin (stepQ G.S G.n)) {x : Site (SequenceAverages.N0 G.T)}
    (hx : G.T.ef x ∈ cube0 G.S G.n k) (ν : Fin 4) :
    |(x ν - crd G.T 0 (kPt G.S G.n k) ν).valMinAbs| ≤ 7 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hs : stepSide G.S G.n = ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hz : G.T.ef (crd G.T 0 (kPt G.S G.n k)) = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [hs] at hkL
    exact ef_crd_of_lat G.T hkL
  have hx' : G.T.ef x ∈ cell (2 * (6 * stepSide G.S G.n))
      (fun ν => G.T.ef (crd G.T 0 (kPt G.S G.n k)) ν +
        ((stepSide G.S G.n / 2 : ℝ) : AddCircle (ellT G.T.L G.T.mT))) := by
    have e := cube0_eq_cell G.S hmk k
    rw [cornerPt_eq_offset, ← hz] at e
    rw [e] at hx
    exact hx
  exact cube0_site_near G.T _ hs hx' ν

include hmM hvd hdN hdN' h10 h10' in
/-- **The fine sites of `□'₀` are the images of those of `□₀`, which lie in `X̂`.** -/
theorem cube0_map (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) :
    G.T.ef ⁻¹' cube0 G.S G.n k ⊆ G.X ∧
      G.τ.map '' (G.T.ef ⁻¹' cube0 G.S G.n k) = G.T'.ef ⁻¹' cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) := by
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have h60 : (60 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    exact_mod_cast sixtyP_lt h10
  have h60' : (60 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast sixtyP_lt' hmM h10'
  refine ⟨fun x hx => ?_, fineSet_cube0_map hmM hvd hdN hdN' hmk hmk' k hkX
    (fun w hw => hd w fun ν => (hw ν).trans (by linarith only [hP0])) (by linarith only [h60, hP0])
    (by linarith only [h60', hP0])⟩
  have hb := cube0_near k hx
  rw [ofs_vma (crd G.T 0 (kPt G.S G.n k)) x]
  exact hd _ fun ν => (hb ν).trans (by linarith only [hP0])

include h10 in
/-- **The sites of `□₀` are the points `x₀ + m` of the box, `m_ν + 1 ≤ 12P`.** -/
theorem cube0_hcube (k : Fin 4 → Fin (stepQ G.S G.n)) :
    ∀ x ∈ fineSet G.S (cube0 G.S G.n k), ∃ m : Fin 4 → ℕ, (∀ ν, m ν + 1 ≤ 12 * G.S.L ^ (G.S.mM + G.n)) ∧
      x = CoreLean.pt (cubeCorner G.S G.n k) m := by
  intro x hx
  obtain ⟨hb, he⟩ := site_cube0_box G.hjk h10 k hx
  exact ⟨_, fun ν => by have := hb ν; dsimp only at this; omega, he.symm⟩

include h10 in
/-- **The box of the side `12P` from the corner lies in `X̂`.** -/
theorem cube0_boxK (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X) :
    ∀ m : Fin 4 → ℕ, (∀ ν, m ν ≤ 12 * G.S.L ^ (G.S.mM + G.n)) → CoreLean.pt (cubeCorner G.S G.n k) m ∈ G.X := by
  intro m hm
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have h60 : 60 * P < SequenceAverages.N0 G.T := sixtyP_lt h10
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ G.S.Lpos
  have hc : cubeCorner G.S G.n k = ofs (crd G.T 0 (kPt G.S G.n k))
      (fun _ => (((P + 1) / 2 : ℕ) : ℤ) - ((6 * P : ℕ) : ℤ)) :=
    cubeCorner_eq_ofs G.S G.n k (by show 2 * (P + 1) < SequenceAverages.N0 G.T; omega)
  have e : CoreLean.pt (cubeCorner G.S G.n k) m = ofs (crd G.T 0 (kPt G.S G.n k))
      (fun ν => (((P + 1) / 2 : ℕ) : ℤ) - ((6 * P : ℕ) : ℤ) + ((m ν : ℕ) : ℤ)) := by
    rw [hc]
    funext ν
    unfold CoreLean.pt ofs
    simp only [Pi.add_apply, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring_nf
    rfl
  rw [e]
  refine hd _ fun ν => ?_
  have h1 : (((P + 1) / 2 : ℕ) : ℤ) ≤ (P : ℤ) := by exact_mod_cast (show (P + 1) / 2 ≤ P by omega)
  have h0 : (0 : ℤ) ≤ (((P + 1) / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
  have hmν : ((m ν : ℕ) : ℤ) ≤ 12 * (P : ℤ) := by exact_mod_cast hm ν
  have hm0 : (0 : ℤ) ≤ ((m ν : ℕ) : ℤ) := Int.natCast_nonneg _
  have e6 : ((6 * P : ℕ) : ℤ) = 6 * (P : ℤ) := by push_cast; ring
  rw [abs_le, e6]
  constructor <;> linarith only [h1, h0, hmν, hm0]

/-- **The inner domain lies in `□₀`.** -/
lemma cubeΩ_sub {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} (Q : PairSetting hG G.S) (hn : G.n + 1 ≤ G.S.k)
    (k : Fin 4 → Fin (stepQ G.S G.n)) :
    G.T.ef ⁻¹' cubeΩ G.S Q G.n hn k ⊆ G.T.ef ⁻¹' cube0 G.S G.n k :=
  fun _ hx => RetainedVariational.retained_support_inner_subset _ _ _ _ hx

/-- **The radius of the boxes of the transports at a cube of the step**: `4L^{n+2}`, `L = 2h + 1`. -/
def cubeR (h n : ℕ) : ℕ := 4 * (2 * h + 1) ^ (n + 2)

/-- `2h + 1 = L` for the walk torus. -/
lemma two_hS_add_one : 2 * SequenceAverages.hS G.T + 1 = G.S.L := (SequenceAverages.L_eq G.T).symm

/-- `L^{n+1}` against `L^j`, `j ≤ n + 1`, and `3L^{n+1} ≤ L^{n+2}`. -/
lemma pow_facts {j : ℕ} (hj : j ≤ G.n + 1) :
    G.S.L ^ j ≤ G.S.L ^ (G.n + 1) ∧ 3 * G.S.L ^ (G.n + 1) ≤ G.S.L ^ (G.n + 2) ∧ 1 ≤ G.S.L ^ (G.n + 1) := by
  have hL3 : 3 ≤ G.S.L := G.S.three_le_L
  refine ⟨Nat.pow_le_pow_right (by omega) hj, ?_, Nat.one_le_pow _ _ G.S.Lpos⟩
  rw [pow_succ G.S.L (G.n + 1), mul_comm]
  exact Nat.mul_le_mul_left _ hL3

/-- **The radius of the averages and of the half blocks fits in the box**: `2⌊(L^j − 1)/2⌋ + radW_j + 1 ≤ R`. -/
lemma cubeR_RR : ∀ j ≤ G.n + 1, 2 * (Blocks.half G.T.L j : ℤ) + (radW (SequenceAverages.hS G.T) j : ℤ) + 1 ≤
    (cubeR (SequenceAverages.hS G.T) G.n : ℤ) := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := pow_facts (G := G) hj
  have hW : radW (SequenceAverages.hS G.T) j ≤ 7 * G.S.L ^ j := by
    have := radW_le (SequenceAverages.hS G.T) G.hS_pos j
    rwa [two_hS_add_one] at this
  have hh : Blocks.half G.T.L j = (G.S.L ^ j - 1) / 2 := rfl
  have hR : cubeR (SequenceAverages.hS G.T) G.n = 4 * G.S.L ^ (G.n + 2) := by
    unfold cubeR; rw [two_hS_add_one]
  have key : 2 * Blocks.half G.T.L j + radW (SequenceAverages.hS G.T) j + 1 ≤ cubeR (SequenceAverages.hS G.T) G.n := by
    rw [hh, hR]; omega
  exact_mod_cast key

/-- **The radius of the boxes of the levels fits**: `radL_j(0) ≤ R`. -/
lemma cubeR_rad : ∀ j ≤ G.n + 1, (radL (SequenceAverages.hS G.T) j 0 : ℤ) ≤ (cubeR (SequenceAverages.hS G.T) G.n : ℤ) := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := pow_facts (G := G) hj
  have hh1 := G.hS_pos
  have hL := two_hS_add_one (G := G)
  have hr := radL_le (SequenceAverages.hS G.T) hh1 j 0
  rw [hL] at hr
  have hc : 0 + 7 * SequenceAverages.hS G.T + 2 ≤ 4 * G.S.L := by omega
  have hm : G.S.L ^ j * (0 + 7 * SequenceAverages.hS G.T + 2) ≤ G.S.L ^ (G.n + 1) * (4 * G.S.L) :=
    Nat.mul_le_mul h1 hc
  have hR : cubeR (SequenceAverages.hS G.T) G.n = 4 * G.S.L ^ (G.n + 2) := by
    unfold cubeR; rw [hL]
  have e : G.S.L ^ (G.n + 1) * (4 * G.S.L) = 4 * G.S.L ^ (G.n + 2) := by ring
  have key : radL (SequenceAverages.hS G.T) j 0 ≤ cubeR (SequenceAverages.hS G.T) G.n := by
    rw [hR, ← e]; exact hr.trans hm
  exact_mod_cast key

/-- **The bonds of the levels fit**: `L^{j−1}(4h' + 2) + L^j ≤ R` for `2h' + 1 = L`. -/
lemma cubeR_b {h' : ℕ} (hh' : 2 * h' + 1 = G.S.L) : ∀ j ≤ G.n + 1,
    (G.S.L : ℤ) ^ (j - 1) * (((4 * h' + 1 : ℕ) : ℤ) + 1) + ((G.S.L ^ j : ℕ) : ℤ) ≤
      (cubeR (SequenceAverages.hS G.T) G.n : ℤ) := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := pow_facts (G := G) hj
  have hL3 : 3 ≤ G.S.L := G.S.three_le_L
  have hR : cubeR (SequenceAverages.hS G.T) G.n = 4 * G.S.L ^ (G.n + 2) := by
    unfold cubeR; rw [two_hS_add_one]
  have hj1 : G.S.L ^ (j - 1 + 1) ≤ G.S.L ^ (G.n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have e : G.S.L ^ (j - 1) * (4 * h' + 1 + 1) = 2 * G.S.L ^ (j - 1 + 1) := by
    rw [pow_succ]
    have : 4 * h' + 1 + 1 = 2 * G.S.L := by omega
    rw [this]; ring
  have key : G.S.L ^ (j - 1) * (4 * h' + 1 + 1) + G.S.L ^ j ≤ cubeR (SequenceAverages.hS G.T) G.n := by
    rw [e, hR]; omega
  have kz : (((G.S.L ^ (j - 1) * (4 * h' + 1 + 1) + G.S.L ^ j : ℕ) : ℤ)) ≤ (cubeR (SequenceAverages.hS G.T) G.n : ℤ) :=
    by exact_mod_cast key
  push_cast at kz ⊢
  exact kz

/-- **`R ≤ P`**: `4L^{n+2} ≤ L^{m_M+n}`, from `80L^{m_w+1} ≤ L^{m_M}` and `m_w ≥ 4`. -/
lemma cubeR_le_P : cubeR (SequenceAverages.hS G.T) G.n ≤ G.S.L ^ (G.S.mM + G.n) := by
  have hL3 : 3 ≤ G.S.L := G.S.three_le_L
  have hMw := G.hMw
  have h4 := G.hmw4
  have h2 : G.S.L ^ 2 ≤ G.S.L ^ (G.mw + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4L : 4 * G.S.L ^ 2 ≤ G.S.L ^ G.S.mM := by omega
  have hR : cubeR (SequenceAverages.hS G.T) G.n = 4 * G.S.L ^ (G.n + 2) := by
    unfold cubeR; rw [two_hS_add_one]
  have e1 : 4 * G.S.L ^ (G.n + 2) = (4 * G.S.L ^ 2) * G.S.L ^ G.n := by ring
  have e2 : G.S.L ^ (G.S.mM + G.n) = G.S.L ^ G.S.mM * G.S.L ^ G.n := pow_add _ _ _
  rw [hR, e1, e2]
  exact Nat.mul_le_mul_right _ h4L

include h10 in
/-- **The tori are large against the box**: `4R < N₀`. -/
lemma cubeR_N : 4 * (cubeR (SequenceAverages.hS G.T) G.n : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
  have h := cubeR_le_P (G := G)
  have h60 := sixtyP_lt h10
  have : 4 * cubeR (SequenceAverages.hS G.T) G.n < SequenceAverages.N0 G.T := by omega
  exact_mod_cast this

include hmM h10' in
/-- The same in the second setting. -/
lemma cubeR_N' : 4 * (cubeR (SequenceAverages.hS G.T) G.n : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
  have h := cubeR_le_P (G := G)
  have h60 := sixtyP_lt' hmM h10'
  have : 4 * cubeR (SequenceAverages.hS G.T) G.n < SequenceAverages.N0 G.T' := by omega
  exact_mod_cast this

/-- **The boxes of the radius `R` about the fine sites of `□₀` lie in `X̂`.** -/
theorem cube0_box (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X) :
    ∀ y, G.T.ef y ∈ cube0 G.S G.n k → ∀ w : Fin 4 → ℤ,
      (∀ i, |w i| ≤ (cubeR (SequenceAverages.hS G.T) G.n : ℤ)) → ofs y w ∈ G.X := by
  intro y hy w hw
  have hb := cube0_near k hy
  have hRP : (cubeR (SequenceAverages.hS G.T) G.n : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    exact_mod_cast cubeR_le_P (G := G)
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [ofs_vma (crd G.T 0 (kPt G.S G.n k)) y, ofs_ofs]
  refine hd _ fun ν => ?_
  rw [Pi.add_apply]
  have t := abs_add_le ((y ν - crd G.T 0 (kPt G.S G.n k) ν).valMinAbs) (w ν)
  linarith only [t, hb ν, hw ν, hRP, hP0]

/-- **`M ≥ L²M_c`** (`eq:block-size`): `m_c + 2 ≤ m_M` for a setting of the pairs. -/
lemma mc_add_two_le {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} {S : SeqDom} (Q : PairSetting hG S) :
    Q.mc + 2 ≤ S.mM := by
  obtain ⟨-, h2, -, -⟩ := Q.block.blockSize_condition Q.isBlock
  rw [Q.block_L, Q.block_Mc] at h2
  have h3 : ((S.L ^ (Q.mc + 2) : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    push_cast at h2 ⊢
    rw [pow_add, mul_comm]
    exact h2
  exact Lattices.SeqDom.le_mM_of_pow_le S (by exact_mod_cast h3)

include hmM hvd hdN hdN' h10 h10' in
/-- **The minimal domains of `□₀` and `□'₀` correspond** at the order `n + 1` (`minimal_geometry`: `□₀` is a union of
cubes of `π_n`, `cube0_map`). -/
theorem cube0_minimal {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} (Q : PairSetting hG G.S)
    (hmcS : Q.mc ≤ G.S'.mT) (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) :
    (∀ i, 1 ≤ i → i ≤ G.n + 1 →
      G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) i =
        G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S G.n k) i)) ∧
    (∀ i, 1 ≤ i → i ≤ G.n + 1 → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (cube0 G.S G.n k) i ⊆ G.X) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hmc2 := mc_add_two_le Q
  have hm₁ := Q.m₁_le
  have hmcT := Q.mc_le
  have hL3 : 3 ≤ G.S.L := G.S.three_le_L
  have hk : G.n + 1 ≤ G.S.k := G.hjk
  have hk' : G.n + 1 ≤ G.S'.k := by rw [G.hk]; exact hk
  have h60 : 60 * P < SequenceAverages.N0 G.T := sixtyP_lt h10
  have h60' : 60 * P < SequenceAverages.N0 G.T' := sixtyP_lt' hmM h10'
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ G.S.Lpos
  have hTm : G.T.mT = G.S.mT := rfl
  have hTk : G.T.k = G.S.k := rfl
  have hTm' : G.T'.mT = G.S'.mT := rfl
  have hTk' : G.T'.k = G.S'.k := rfl
  -- the sizes of `minimal_geometry`
  have hX3 : 3 * G.S.L ^ (Q.mc + (G.n + 1)) ≤ P := by
    have h1 : G.S.L ^ (Q.mc + (G.n + 1)) * G.S.L ≤ P := by
      rw [← pow_succ, hP]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : G.S.L ^ (Q.mc + (G.n + 1)) * 3 ≤ G.S.L ^ (Q.mc + (G.n + 1)) * G.S.L := Nat.mul_le_mul_left _ hL3
    omega
  have hm1X : G.S.L ^ Q.P.m₁ ≤ G.S.L ^ (Q.mc + (G.n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsz : 2 * (G.S.L ^ (Q.mc + (G.n + 1)) + 27 * G.S.L ^ (Q.mc + (G.n + 1)) + G.S.L ^ Q.P.m₁ + 1) <
      SequenceAverages.N0 G.T := by omega
  have hsz' : 2 * (G.S.L ^ (Q.mc + (G.n + 1)) + 27 * G.S.L ^ (Q.mc + (G.n + 1)) + G.S.L ^ Q.P.m₁ + 1) <
      SequenceAverages.N0 G.T' := by omega
  have hvd' : G.τ.isId = false → ∀ μ, ((G.S.L ^ (Q.mc + (G.n + 1)) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
    (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ (by omega))).trans (hvd h μ)
  -- `□₀` and `□'₀` are unions of cubes of `π_n`
  have hY : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (stepCube G.S G.n k) := by
    obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S G.n k
    rw [e]
    exact isCubeUnion_scaleCube G.S (gridSide_pos G.S G.S.mM G.n) y hy
  have hU : IsCubeUnion G.T (piSide (S := G.T) G.S.mM G.n) (cube0 G.S G.n k) := isCubeUnion_tildeIter G.S hY 5
  have hY' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) G.n)
      (stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) := by
    obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)
    rw [e]
    exact isCubeUnion_scaleCube G.S' (gridSide_pos G.S' G.S'.mM G.n) y hy
  have hU' : IsCubeUnion G.T' (piSide (S := G.T') G.S.mM G.n) (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) := by
    obtain ⟨C₀, hC₀, e₀⟩ := isCubeUnion_tildeIter G.S' hY' 5
    have hs : gridSide G.S' (G.S'.L ^ G.S'.mM) G.n = piSide (S := G.T') G.S.mM G.n := gridSide_eq_piSideT' hmM G.n
    refine ⟨C₀, by rw [← hs]; exact hC₀, ?_⟩
    show cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) = cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) C₀
    rw [← hs]
    exact e₀
  obtain ⟨C, hC, hCe⟩ := hU
  obtain ⟨C', hC', hCe'⟩ := hU'
  obtain ⟨hWX, hWW⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  obtain ⟨hZ, hZe⟩ : Odd (G.S.L ^ (G.S.mM + (G.n + 1 - 1))) := G.S.L_odd.pow
  obtain ⟨hΩ, hΩX, -, -⟩ := G.minimal_geometry (m₁ := Q.P.m₁) (mc := Q.mc) (m := G.n + 1) (R₂ := 0) (hZ := hZ)
    (a := G.S.mM) hk hk' hmcT hmcS (by omega) le_rfl (by omega) hZe.symm (by omega) (by omega) hsz hsz'
    (by simp) G.S.mM_le (by rw [hmM.symm]; exact G.S'.mM_le) hvd' hC hC'
    (by show G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) G.S.mM G.n) C ⊆ G.X; rw [← hCe]; exact hWX)
    (by
      show G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) C' =
        G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) G.S.mM G.n) C)
      rw [← hCe, ← hCe']; exact hWW.symm)
  simp only [Nat.add_sub_cancel] at hΩ hΩX
  rw [← hCe, ← hCe'] at hΩ
  rw [← hCe] at hΩX
  exact ⟨hΩ, hΩX⟩

end WGrid
end GridMaps
end CoreLean
