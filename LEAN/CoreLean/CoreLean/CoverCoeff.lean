module

public import CoreLean.PolarisationKernel
public import CoreLean.CoverExtend
public import CoreLean.CoverDecay

@[expose] public section

/-! # The coefficients of the two polarisations

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The sums": "The lifts are
`B₁ ∘ p = Σ_rT𝟏_{rb̃}` and `B₂ ∘ p = Σ_rT𝟏_{rb̃'}`, so that, by the invariance of `Π'` under the translations of `𝒫`,
`∂_s∂_tΦ'|_{s=t=0} = t₀Σ_{r₁,r₂}Π'(r₁b̃, r₂b̃') = t₀N⁴Σ_rΠ'(b̃, rb̃')`".

* The polarisation at the data `X𝟏_b`, `Y𝟏_{b'}` is `Π(b, b')tr(XY)` (`coeff_single`), and at their lifts the sum of
  `Π'` over the bonds over `b` and over `b'` (`coeff_lift_single`), the lift of `X𝟏_b` being `X` times the indicator of
  the bonds over `b` (`liftDataL_single`).
* The kernel is invariant under the translations of the level `j` (`polK_translate`, `prop:polarisation`(ii) with the
  identity permutation), and the bonds over `⟨y, y + e_μ⟩` are the bonds `⟨y', y' + e_μ⟩` with `py' = y`
  (`sum_fibre_bond`); so the double sum over the fibres is `D` times the sum of the kernel over a fibre
  (`fibre_double_sum`).
* `coeff_single`, `liftDataL_single`, `coeff_lift_single`, `polK_translate`, `sum_fibre_bond`, `fibre_double_sum`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField PairConcrete Polarisation Matrix

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The polarisation at single bonds.** -/
lemma coeff_single {ι : Type*} [Fintype ι] [DecidableEq ι] {hG : G.LieInput}
    (Pol : (ι → G.lieCSubmodule hG) → (ι → G.lieCSubmodule hG) → ℂ) (P : ι → ι → ℂ)
    (hexp : ∀ B₁ B₂, Pol B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (b b' : ι) (X Y : G.lieCSubmodule hG) :
    Pol (Pi.single b X) (Pi.single b' Y) = P b b' * trace ((X : Mat) * (Y : Mat)) := by
  rw [hexp, Finset.sum_eq_single b, Finset.sum_eq_single b']
  · simp
  · intro c _ hc; simp [Pi.single_eq_of_ne hc]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun c' _ => ?_
    simp [Pi.single_eq_of_ne hc]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {S S' : SeqDom} {d : ℕ} {hG : G.LieInput} (Q : PairSetting hG S) (Q' : PairSetting hG S') {j : ℕ}
  (hj : j ≤ S.k) (hj' : j ≤ S'.k)

open Classical in
lemma liftDataL_single (hc : IsCover S S' d) (b : LBond (zoneT S Q univ j hj)) (X : G.lieCSubmodule hG) :
    liftDataL Q Q' hj hj' hc (Pi.single b X) = fun c' => if coverBond Q Q' hj hj' hc c' = b then X else 0 := by
  classical
  funext c'
  show (Pi.single b X : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (coverBond Q Q' hj hj' hc c') = _
  by_cases h : coverBond Q Q' hj hj' hc c' = b
  · rw [h]; simp
  · simp [h]

open Classical in
/-- **The polarisation at the lifts of single bonds.** -/
lemma coeff_lift_single (hc : IsCover S S' d) (Pol' : (LBond (zoneT S' Q' univ j hj') → G.lieCSubmodule hG) →
    (LBond (zoneT S' Q' univ j hj') → G.lieCSubmodule hG) → ℂ) (P' : LBond (zoneT S' Q' univ j hj') → LBond (zoneT S' Q' univ j hj') → ℂ)
    (hexp' : ∀ B₁ B₂, Pol' B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (b b' : LBond (zoneT S Q univ j hj)) (X Y : G.lieCSubmodule hG) :
    Pol' (liftDataL Q Q' hj hj' hc (Pi.single b X)) (liftDataL Q Q' hj hj' hc (Pi.single b' Y)) =
      (∑ c₁ ∈ Finset.univ.filter (fun c => coverBond Q Q' hj hj' hc c = b),
        ∑ c₂ ∈ Finset.univ.filter (fun c => coverBond Q Q' hj hj' hc c = b'), P' c₁ c₂) *
        trace ((X : Mat) * (Y : Mat)) := by
  classical
  rw [hexp', liftDataL_single, liftDataL_single, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_filter]
  by_cases h₁ : coverBond Q Q' hj hj' hc c₁ = b
  · simp only [h₁, ↓reduceIte]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    by_cases h₂ : coverBond Q Q' hj hj' hc c₂ = b'
    · simp only [h₂, ↓reduceIte]
    · simp only [h₂, ↓reduceIte, ZeroMemClass.coe_zero, mul_zero, Matrix.trace_zero, zero_mul]
  · simp only [h₁, ↓reduceIte, ZeroMemClass.coe_zero, zero_mul, Matrix.trace_zero, mul_zero,
      Finset.sum_const_zero]

omit [NeZero N] in
lemma bondImg_id {n : ℕ} (k y : Site n) (μ : Fin 4) :
    (⟨Equiv.refl _, fun _ => false⟩ : SignedPerm).bondImg k (μ, y) = (μ, y + k) := by
  unfold SignedPerm.bondImg
  simp only [Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  simp [SignedPerm.apply, SignedPerm.sgn]

/-- **The kernel is invariant under the translations of the level `j`.** -/
theorem polK_translate (Pc : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hcoeff : ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))} (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (c c' : LBond (zoneT S Q univ j hj)),
      Pc (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) c) (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) c') =
        lbSign P (zoneT S Q univ j hj) c * lbSign P (zoneT S Q univ j hj) c' * Pc c c')
    (k y₁ y₂ : Site (nn (hS S) S.mT S.k j)) (μ ν : Fin 4) :
    Pc (zoneBond S Q hj (y₁ + k) μ) (zoneBond S Q hj (y₂ + k) ν) = Pc (zoneBond S Q hj y₁ μ) (zoneBond S Q hj y₂ ν) := by
  have hmem : levelPoint S j k ∈ S.TL j := levelPoint_mem_lattice S hj k
  have hef : S.ef (crd S 0 (levelPoint S j k)) = levelPoint S j k :=
    BlockFormDirichlet.LayerBump.ef_crd0 S (SFBounds.T_zero_of_mem S hmem)
  have ht : (zoneT S Q univ j hj).ef (crd S 0 (levelPoint S j k)) ∈ (zoneT S Q univ j hj).TL j := by
    show S.ef (crd S 0 (levelPoint S j k)) ∈ S.TL j
    rw [hef]; exact hmem
  have hlev : SignedPerm.levelTrans S j (crd S 0 (levelPoint S j k)) = k := by
    unfold SignedPerm.levelTrans
    rw [hef, RetainedInteriorStraddling.levelCoordinates S hj]
  set P : SignedPerm := ⟨Equiv.refl _, fun _ => false⟩
  have h := hcoeff P ht (zoneBond S Q hj y₁ μ) (zoneBond S Q hj y₂ ν)
  have e₁ := lbImg_zoneBond S Q hj P ht hlev y₁ μ
  have e₂ := lbImg_zoneBond S Q hj P ht hlev y₂ ν
  rw [bondImg_id] at e₁ e₂
  rw [e₁, e₂] at h
  simp only [lbSign, P, Bool.false_eq_true, ↓reduceIte, one_mul] at h
  exact h

open Classical in
/-- **The bonds over `⟨y, y + e_μ⟩`** are the bonds `⟨y', y' + e_μ⟩` with `py' = y`. -/
lemma sum_fibre_bond (hc : IsCover S S' d) {A : Type*} [AddCommMonoid A] (f : LBond (zoneT S' Q' univ j hj') → A) (y : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4) :
    ∑ c ∈ Finset.univ.filter (fun c => coverBond Q Q' hj hj' hc c = zoneBond S Q hj y μ), f c =
      ∑ y' ∈ Finset.univ.filter (fun y' => criticalRegularPeriodReduction (coverDvd hc j) y' = y),
        f (zoneBond S' Q' hj' y' μ) := by
  classical
  rw [Finset.sum_filter, ← (zoneBond_bijective S' Q' hj').sum_comp, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [coverBond_zoneBond]
  have hiff : ∀ κ, zoneBond S Q hj (criticalRegularPeriodReduction (coverDvd hc j) y') κ = zoneBond S Q hj y μ ↔
      criticalRegularPeriodReduction (coverDvd hc j) y' = y ∧ κ = μ := fun κ => by
    constructor
    · intro h
      have := (zoneBond_bijective S Q hj).1 (a₁ := (criticalRegularPeriodReduction (coverDvd hc j) y', κ))
        (a₂ := (y, μ)) h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]
  simp only [hiff]
  by_cases hy : criticalRegularPeriodReduction (coverDvd hc j) y' = y
  · simp only [hy, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hy, false_and, ↓reduceIte, Finset.sum_const_zero]

open Classical in
/-- **The double sum over two fibres is `D` times the sum of the kernel over a fibre.** -/
lemma fibre_double_sum (hc : IsCover S S' d) (P' : LBond (zoneT S' Q' univ j hj') → LBond (zoneT S' Q' univ j hj') → ℂ)
    (hT : ∀ (k y₁ y₂ : Site (nn (hS S') S'.mT S'.k j)) (μ ν : Fin 4),
      P' (zoneBond S' Q' hj' (y₁ + k) μ) (zoneBond S' Q' hj' (y₂ + k) ν) =
        P' (zoneBond S' Q' hj' y₁ μ) (zoneBond S' Q' hj' y₂ ν))
    (μ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k j)) :
    ∑ c₁ ∈ Finset.univ.filter (fun c => coverBond Q Q' hj hj' hc c = zoneBond S Q hj 0 μ),
      ∑ c₂ ∈ Finset.univ.filter (fun c => coverBond Q Q' hj hj' hc c = zoneBond S Q hj x ν), P' c₁ c₂ =
    ((Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
        criticalRegularPeriodReduction (coverDvd hc j) y' = 0).card : ℂ) *
      ∑ y' ∈ Finset.univ.filter (fun y' => criticalRegularPeriodReduction (coverDvd hc j) y' = x),
        polK S' Q' hj' P' μ ν y' := by
  classical
  rw [sum_fibre_bond Q Q' hj hj' hc _ 0 μ]
  simp only [sum_fibre_bond Q Q' hj hj' hc _ x ν]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
  have hy₁0 : criticalRegularPeriodReduction (coverDvd hc j) y₁ = 0 := (Finset.mem_filter.1 hy₁).2
  refine Finset.sum_nbij' (fun y₂ => y₂ - y₁) (fun y₂ => y₂ + y₁) (fun y₂ hy₂ => ?_) (fun y₂ hy₂ => ?_)
    (fun y₂ _ => sub_add_cancel y₂ y₁) (fun y₂ _ => add_sub_cancel_right y₂ y₁) (fun y₂ _ => ?_)
  · rw [Finset.mem_filter] at hy₂ ⊢
    rw [red_sub, hy₂.2, hy₁0, sub_zero]; exact ⟨Finset.mem_univ _, rfl⟩
  · rw [Finset.mem_filter] at hy₂ ⊢
    rw [red_add, hy₂.2, hy₁0, add_zero]; exact ⟨Finset.mem_univ _, rfl⟩
  · unfold polK
    have := hT y₁ 0 (y₂ - y₁) μ ν
    rw [zero_add, sub_add_cancel] at this
    exact this

end Cover
end CoreLean

end
