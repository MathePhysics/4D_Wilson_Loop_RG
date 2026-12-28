module

public import CoreLean.CoverInfinite
public import CoreLean.OldFamilyFull

@[expose] public section

/-! # Families of terms at all scales with the values of a step at the scales `1 ≤ j ≤ n`

The parts (iii) and (iv) of `prop:localised-action` are stated for families of regular terms and coefficients at all
scales `j ≤ k`. The step has coefficients at the scales `1 ≤ j ≤ n` only, and the old terms read no other scale. At the
other scales we take the family `0`, whose coefficient is `0`.
* `cutTerms` : the terms at the points of `T^{(j)} ∩ X`, or `0`.
* `isRefCoefficient_zero` : `0` is a coefficient of a family of terms `0`.
* `isRefCoefficient_cutTerms` : a coefficient of `T` is one of `cutTerms T`. -/

open Set Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

theorem applyT_mem_TL (S : SeqDom) {j : ℕ} (P : SignedPerm) {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j) :
    P.applyT z ∈ S.TL j := by
  intro ν
  obtain ⟨r, hr⟩ := hz (P.σ.symm ν)
  unfold SignedPerm.applyT
  by_cases h : P.neg (P.σ.symm ν)
  · refine ⟨-r, ?_⟩
    simp only [h, ite_true]
    rw [hr]
    push_cast
    rw [neg_mul, AddCircle.coe_neg]
  · exact ⟨r, by simp only [h]; exact hr⟩

theorem add_mem_TL (S : SeqDom) {j : ℕ} {z w : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j) (hw : w ∈ S.TL j) :
    z + w ∈ S.TL j := by
  intro ν
  obtain ⟨r, hr⟩ := hz ν
  obtain ⟨s, hs⟩ := hw ν
  refine ⟨r + s, ?_⟩
  rw [Pi.add_apply, hr, hs, ← AddCircle.coe_add]
  push_cast
  rw [add_mul]

omit [NeZero N] in
lemma isMul_of_dvd {n a b : ℕ} (h : a ∣ b) {u : ZMod n} (hu : Blocks.IsMul b u) : Blocks.IsMul a u := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨r, rfl⟩ := hu
  exact ⟨c * r, by push_cast; ring⟩

open Classical in
/-- **The terms of `T` at the points `z ∈ T^{(j)} ∩ X`, if `p` holds, and `0` elsewhere.** The conditions of
`def:regular-terms` read the terms at these points only. -/
def cutTerms {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ} (hE₀ : 0 ≤ E₀) (p : Prop)
    (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ) : OldFamily (S := S) Q j α₀ α₁ E₀ κ where
  dom := T.dom
  E := fun X q z => if p ∧ z ∈ S.TL j ∩ X then T.E X q z else 0
  holo := fun X hX z hz _ c r f hf U hm => by
    by_cases hp : p
    · simp only [hp, hz, and_self, ite_true]
      exact T.holo X hX z hz c r f hf U hm
    · simp only [hp, false_and, ite_false]
      exact differentiableOn_const _
  gauge_inv := fun X hX z hz q hq h₁ h₂ w hw => by
    by_cases hp : p
    · simp only [hp, hz, and_self, ite_true]
      exact T.gauge_inv X hX z hz q hq h₁ h₂ w hw
    · simp only [hp, false_and, ite_false]
  bound := fun X hX z hz q hq => by
    by_cases hp : p
    · simp only [hp, hz, and_self, ite_true]
      exact T.bound X hX z hz q hq
    · simp only [hp, false_and, ite_false, norm_zero]
      positivity
  sum_covariant := fun hj => by
    by_cases hp : p
    · obtain ⟨ε, hε, h⟩ := T.sum_covariant hj
      have hs : ∀ (U : Config N (SequenceAverages.N0 S)), ∀ z ∈ S.TL j,
          regularSumAt hG j (fun X q z => if p ∧ z ∈ S.TL j ∩ X then T.E X q z else 0) U z =
            regularSumAt hG j T.E U z := fun U z hz =>
        finsum_congr fun X => finsum_congr fun hX => ite_eq_left ⟨hp, hz, hX.2⟩
      refine ⟨ε, hε, fun r B hB hBε U hU h₁ h₂ => ?_⟩
      refine (finsum_congr fun z => finsum_congr fun hz => hs _ z hz).trans ((h r B hB hBε U hU h₁ h₂).trans ?_)
      exact (finsum_congr fun z => finsum_congr fun hz => hs _ z hz).symm
    · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => by simp [regularSumAt, hp]⟩
  grid_covariant := fun t ht X hX hs z hz q U hq hq' => by
    by_cases hp : p
    · have hz' : z + S.ef t ∈ S.TL j ∩ (fun z => z + S.ef t) '' X :=
        ⟨add_mem_TL S hz.1 (ef_mem_TL_of S fun ν => isMul_of_dvd (pow_dvd_pow _ (Nat.le_add_left _ _)) (ht ν)), z, hz.2, rfl⟩
      simp only [hp, hz, hz', and_self, ite_true]
      exact T.grid_covariant t ht X hX hs z hz q U hq hq'
    · simp only [hp, false_and, ite_false]
  perm_covariant := fun P hP X hX z hz q U hq h₁ h₂ hq' => by
    by_cases hp : p
    · have hz' : P.applyT z ∈ S.TL j ∩ P.applyT '' X := ⟨applyT_mem_TL S P hz.1, z, hz.2, rfl⟩
      simp only [hp, hz, hz', and_self, ite_true]
      exact T.perm_covariant P hP X hX z hz q U hq h₁ h₂ hq'
    · simp only [hp, false_and, ite_false]
  interior_local := fun X hX z hz q hq q' hq' h₁ h₂ => by
    by_cases hp : p
    · simp only [hp, hz, and_self, ite_true]
      exact T.interior_local X hX z hz q hq q' hq' h₁ h₂
    · simp only [hp, false_and, ite_false]

theorem polC9_nonneg {a₆ C₂₀ δ Ct α₀ α₁ E₀ M : ℝ} (hCt : 0 ≤ Ct) (hE₀ : 0 ≤ E₀) :
    0 ≤ Cover.polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ M := by
  unfold Cover.polC9
  have h : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x => by positivity
  exact mul_nonneg hCt (mul_nonneg (mul_nonneg (by positivity) (h _)) hE₀)

/-- **`0` is a coefficient of the family `0`** for every reference length `ℓ_r ≤ ℓ_𝕋`. -/
theorem isRefCoefficient_zero (hsimple : SimpleLie hG) {S : SeqDom} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)
    (c : ZoneChart S Q univ j hj) {a₆ C₂₀ δ Ct Cs α₀ α₁ E₀ κ : ℝ} (hCt : 0 ≤ Ct) (hCs : 0 ≤ Cs) (hE₀ : 0 ≤ E₀)
    (F : OldFamily (S := S) Q j α₀ α₁ E₀ κ) (hF : F.E = fun _ _ _ => 0) {ℓr : ℝ} (hℓ : ℓr ≤ ellT S.L S.mT) :
    Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c F 0 ℓr := by
  refine ⟨hℓ, fun P hP => ?_⟩
  -- the form of the family is `0`
  have hform : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      polForm S c F.E B₁ B₂ = 0 := fun B₁ B₂ => by
    have h0 : polPhi S c F.E = 0 := by
      funext B
      simp [polPhi, regularSumAt, hF]
    unfold polForm
    rw [h0]
    have h1 := congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℂ) (E := LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
      two_ne_zero (0 : ℂ)) 0
    have h2 := congrArg (fun T => T ![B₁, B₂]) h1
    exact h2
  -- so its coefficients are `0`
  obtain ⟨-, X₀, hX₀, Y₀, hY₀, hXY⟩ := hsimple
  have hX₀0 : X₀ ≠ 0 := fun h => hXY (by rw [h]; simp)
  have htr : trace (X₀ * X₀ᴴ) ≠ 0 := fun h => hX₀0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  classical
  have hP0 : P = 0 := by
    funext b₀ b₀'
    have h := hP (Pi.single b₀ ⟨X₀, hX₀⟩) (Pi.single b₀' ⟨X₀ᴴ, GaugeGroup.conjTranspose_mem_lieC hX₀⟩)
    rw [hform, Finset.sum_eq_single b₀ (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Finset.sum_eq_single b₀' (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at h
    simp only [Pi.single_eq_same] at h
    exact (mul_eq_zero.1 h.symm).resolve_right htr
  have hb : Cover.polBeta S Q hj P = 0 := by
    simp [Cover.polBeta, polK, hP0]
  rw [hb]
  have h9 := polC9_nonneg (a₆ := a₆) (C₂₀ := C₂₀) (δ := δ) (α₀ := α₀) (α₁ := α₁) (M := (S.L : ℝ) ^ S.mM) hCt hE₀
  simp only [Complex.ofReal_zero, sub_zero, norm_zero]
  positivity

theorem OldFamily.IsInvariant.cut {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ} (hE₀ : 0 ≤ E₀) (p : Prop)
    {T : OldFamily (S := S) Q j α₀ α₁ E₀ κ} (h : T.IsInvariant) : (cutTerms hE₀ p T).IsInvariant := fun X hX z hz q hq w hw => by
  by_cases hp : p
  · exact (ite_eq_left ⟨hp, hz⟩).trans ((h X hX z hz q hq w hw).trans (ite_eq_left ⟨hp, hz⟩).symm)
  · exact (ite_eq_right fun h => hp h.1).trans (ite_eq_right fun h => hp h.1).symm

theorem OldFamily.IsFull.cut {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ} (hE₀ : 0 ≤ E₀) (p : Prop)
    {T : OldFamily (S := S) Q j α₀ α₁ E₀ κ} (h : T.IsFull) : (cutTerms hE₀ p T).IsFull := ⟨h.set_eq, h.arg, h.inv.cut hE₀ p⟩

/-- **A coefficient of `T` is one of `cutTerms T`**: the form reads the terms at the points of `T^{(j)}` and the domains
which contain them. -/
theorem isRefCoefficient_cutTerms {S : SeqDom} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)
    (c : ZoneChart S Q univ j hj) {a₆ C₂₀ δ Ct Cs α₀ α₁ E₀ κ : ℝ} (hE₀ : 0 ≤ E₀) {p : Prop} (hp : p)
    (F : OldFamily (S := S) Q j α₀ α₁ E₀ κ) {β ℓr : ℝ}
    (h : Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c F β ℓr) :
    Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c (cutTerms hE₀ p F) β ℓr := by
  have h0 : polPhi S c (cutTerms hE₀ p F).E = polPhi S c F.E := by
    funext B
    refine Finset.sum_congr rfl fun y _ => finsum_congr fun X => finsum_congr fun hX => ?_
    exact ite_eq_left ⟨hp, levelPoint_mem_lattice S hj y, hX.2⟩
  refine ⟨h.1, fun P hP => h.2 P fun B₁ B₂ => ?_⟩
  rw [← hP B₁ B₂]
  unfold polForm
  rw [h0]

end RetainedSmallField
end CoreLean
