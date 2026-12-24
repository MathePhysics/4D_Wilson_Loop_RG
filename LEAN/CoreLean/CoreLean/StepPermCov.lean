module

public import CoreLean.StepGridCov
public import CoreLean.GridGoodReal
public import CoreLean.CubeRepCharts

@[expose] public section

/-! # The covariance of the new terms under the permutations of the coordinates

BALABAN_CORE.tex, `lem:permuted-grid-maps` and `thm:small-field-step`(i), the property (vi) of `def:regular-terms`. A permutation `P` of the
coordinates is a grid map of a domain onto its image, with `𝕋' = 𝕋`, the vector `v = 0`, and permuted directions. For a real pair the
averages of `sec:averaging` are good, since its plaquettes are small (`sgoodCOn_of_plaq`), and the old families correspond by their property
(vi). Hence `new_terms_region` applies.
* `apply_pos`, `applyT_pos`, `fineSet_perm`, `cubeUnion_perm`, `permutePair_apply`: the images under a permutation;
* `exists_permMap`: the permutation as a grid map;
* `permCorr`: the property (vi) of the old families gives the hypothesis of (ii);
* `new_perm_covariant`: the theorem. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps

variable {N : ℕ} [NeZero N]

section Perm

variable (S : SeqDom) (P : SignedPerm)

omit [NeZero N] in
lemma apply_pos (hP : ∀ μ, P.neg μ = false) {m : ℕ} (x : Site m) (ν : Fin 4) : P.apply x ν = x (P.σ.symm ν) := by
  show P.sgn (P.σ.symm ν) * x (P.σ.symm ν) = _
  unfold SignedPerm.sgn
  rw [hP]
  exact one_mul _

lemma applyT_pos (hP : ∀ μ, P.neg μ = false) {p : ℝ} (z : Tor p) (ν : Fin 4) : P.applyT z ν = z (P.σ.symm ν) := by
  unfold SignedPerm.applyT
  rw [hP]
  rfl

lemma ef_perm (x : Site (SequenceAverages.N0 S)) : S.ef (P.apply x) = P.applyT (S.ef x) :=
  add_right_cancel ((SFBounds.ef_add S (P.apply x) 0).symm.trans (P.ef_iso S x 0))

/-- `P(X̂) = (PX)^`. -/
lemma fineSet_perm (Y : Set (Tor (ellT S.L S.mT))) :
    RetainedSmallField.fineSet S (P.applyT '' Y) = P.apply '' RetainedSmallField.fineSet S Y := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    refine ⟨P.inv x, ?_, P.apply_inv' x⟩
    have e : S.ef (P.inv x) = z := P.applyT_inj' (by rw [← ef_perm, P.apply_inv', hzx])
    show S.ef (P.inv x) ∈ Y
    rw [e]; exact hz
  · rintro ⟨y, hy, rfl⟩
    exact ⟨S.ef y, hy, (ef_perm S P y).symm⟩

lemma dist_applyT (hP : ∀ μ, P.neg μ = false) {p : ℝ} (z w : Tor p) : dist (P.applyT z) (P.applyT w) = dist z w := by
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun ν => ?_) ((dist_pi_le_iff dist_nonneg).2 fun ν => ?_)
  · rw [applyT_pos P hP, applyT_pos P hP]; exact dist_le_pi_dist z w _
  · have h := dist_le_pi_dist (P.applyT z) (P.applyT w) (P.σ ν)
    rwa [applyT_pos P hP, applyT_pos P hP, Equiv.symm_apply_apply] at h

variable {S}

/-- The image of a union of cubes. -/
lemma cubeUnion_perm (hP : ∀ μ, P.neg μ = false) {s : ℝ} {X : Set (Tor (ellT S.L S.mT))} (hX : IsCubeUnion S s X) :
    IsCubeUnion S s (P.applyT '' X) := by
  obtain ⟨C, hC, rfl⟩ := hX
  refine ⟨P.applyT '' C, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ ν
    rw [applyT_pos P hP]
    exact hC hc _
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨_, ⟨c, hc, rfl⟩, Metric.mem_closedBall.2 ((dist_applyT P hP z c).le.trans (Metric.mem_closedBall.1 hzc))⟩
    · intro hy
      obtain ⟨_, ⟨c, hc, rfl⟩, hyc⟩ := mem_iUnion₂.1 hy
      have e : P.applyT (fun μ => y (P.σ μ)) = y := funext fun ν => by
        rw [applyT_pos P hP, Equiv.apply_symm_apply]
      refine ⟨_, mem_iUnion₂.2 ⟨c, hc, Metric.mem_closedBall.2 ?_⟩, e⟩
      rw [← dist_applyT P hP, e]
      exact Metric.mem_closedBall.1 hyc

variable (S)

/-- The transported pair at the image of a bond. -/
lemma permutePair_apply (hP : ∀ μ, P.neg μ = false) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (h : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S X))
    (h' : (P.σ μ, P.apply x) ∈ supportBondSet S (RetainedSmallField.fineSet S (P.applyT '' X))) :
    (permutePair S P q).1 ⟨(P.σ μ, P.apply x), h'⟩ = q.1 ⟨(μ, x), h⟩ ∧
      (permutePair S P q).2 ⟨(P.σ μ, P.apply x), h'⟩ = q.2 ⟨(μ, x), h⟩ := by
  constructor
  · show P.config 0 (pairConfig S q) (P.σ μ) (P.apply x) = _
    unfold SignedPerm.config
    have e : P.inv (P.apply x - 0) = x := (congrArg P.inv (sub_zero (P.apply x))).trans (P.inv_apply' x)
    rw [hP, Equiv.symm_apply_apply, e]
    exact dite_eq_left h
  · show P.form (pairConfig S q) (formValue S X q.2) (P.σ μ) (P.apply x) = _
    unfold SignedPerm.form
    rw [hP, P.inv_apply', Equiv.symm_apply_apply]
    exact dite_eq_left h

/-- **A permutation of the coordinates is a grid map** of any set of sites (`def:grid-maps` with `𝕋' = 𝕋` and `v = 0`). -/
theorem exists_permMap (n : ℕ) (hP : ∀ μ, P.neg μ = false) (X₀ : Set (Site (SequenceAverages.N0 S))) :
    ∃ τ : GridMap S S n X₀, τ.σ = P.σ ∧ ∀ x, τ.map x = P.apply x :=
  ⟨{ map := P.apply
     σ := P.σ
     isId := true
     id_spec := fun _ => ⟨rfl, fun x _ μ => by rw [apply_pos P hP, Equiv.symm_apply_apply]⟩
     lift := fun _ => 0
     v := 0
     corner := 0
     side := 0
     lift_spec := fun h => Bool.noConfusion h
     lift_box := fun h => Bool.noConfusion h
     side_lt := fun h => Bool.noConfusion h
     v_dvd := fun h => Bool.noConfusion h
     map_spec := fun h => Bool.noConfusion h }, rfl, fun _ => rfl⟩

end Perm

/-- **The hypothesis of `thm:small-field-step`(ii) on the old families for a permutation is their property (vi).** -/
theorem permCorr {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
    {Z : Set 𝒢.Tr} {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))} (P : SignedPerm) (hP : ∀ μ, P.neg μ = false)
    (τ : GridMap 𝒢.S 𝒢.S n X₀) (hσ : τ.σ = P.σ) (hτ : ∀ x, τ.map x = P.apply x)
    (hsp : ∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ Z, IsLocDomain 𝒢.S j Y → ∀ Y', IsLocDomain 𝒢.S j Y' → MapsOnto 𝒢 𝒢 τ Y Y' →
      ∀ q ∈ pairSpace₂ 𝒢.Q j Y α₀ α₁, ∀ q' : PairOn (N := N) 𝒢.S Y', PairCorr 𝒢 𝒢 τ q q' → q' ∈ pairSpace₂ 𝒢.Q j Y' α₀ α₁) :
    TermsCorr 𝒢 𝒢 𝒞 𝒞 τ Z := by
  intro j h1 h2 Y hYZ hY Y' hY' hon x hxY hxT q hq q' hqq hr
  have hmap : τ.map = P.apply := funext hτ
  have hmn : 𝒢.S.mM + j ≤ 𝒢.S.mT + 𝒢.S.k := by have := 𝒢.S.mM_le; have := 𝒢.step.lt_k; omega
  have hcu := cubeUnion_perm P hP hY.isCubeUnion
  have hfs : RetainedSmallField.fineSet 𝒢.S Y' = RetainedSmallField.fineSet 𝒢.S (P.applyT '' Y) := by
    rw [fineSet_perm, ← hmap]; exact hon.symm
  obtain rfl : Y' = P.applyT '' Y :=
    (cubeUnion_sub hmn hY'.isCubeUnion hcu hfs.subset).antisymm (cubeUnion_sub hmn hcu hY'.isCubeUnion hfs.ge)
  -- the pair is the transported one
  have hb : ∀ b : XBonds 𝒢.S (P.applyT '' Y), q'.1 b = (permutePair 𝒢.S P q).1 b ∧ q'.2 b = (permutePair 𝒢.S P q).2 b := by
    rintro ⟨⟨μ', y⟩, hb⟩
    obtain ⟨μ, rfl⟩ := P.σ.surjective μ'
    obtain ⟨x, hx, rfl⟩ := (fineSet_perm 𝒢.S P Y).subset hb.1
    obtain ⟨y', hy', he⟩ := (fineSet_perm 𝒢.S P Y).subset hb.2
    have hu : P.apply (unit _ μ) = unit (SequenceAverages.N0 𝒢.S) (P.σ μ) := funext fun ν => by
      rw [apply_pos P hP]
      unfold unit
      by_cases h : ν = P.σ μ
      · subst h; rw [Equiv.symm_apply_apply]; simp
      · have h' : P.σ.symm ν ≠ μ := fun e => h (by rw [← e, Equiv.apply_symm_apply])
        simp [h, h']
    have hxy : y' = x + unit _ μ := by
      have he' : P.apply y' = P.apply (x + unit _ μ) := by rw [P.apply_add, hu]; exact he
      rw [← P.inv_apply' y', he', P.inv_apply']
    have hbx : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) := ⟨hx, hxy ▸ hy'⟩
    obtain ⟨h3, h4⟩ := permutePair_apply 𝒢.S P hP q hbx hb
    have key : ∀ ν y (_ : ν = P.σ μ) (_ : y = P.apply x)
        (h' : (ν, y) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (P.applyT '' Y))),
        q'.1 ⟨(ν, y), h'⟩ = q.1 ⟨(μ, x), hbx⟩ ∧ q'.2 ⟨(ν, y), h'⟩ = q.2 ⟨(μ, x), hbx⟩ →
        q'.1 ⟨(P.σ μ, P.apply x), hb⟩ = q.1 ⟨(μ, x), hbx⟩ ∧ q'.2 ⟨(P.σ μ, P.apply x), hb⟩ = q.2 ⟨(μ, x), hbx⟩ := by
      rintro _ _ rfl rfl h' h; exact h
    have hσμ : τ.σ μ = P.σ μ := by rw [hσ]
    have hbτ : (τ.σ μ, τ.map x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (P.applyT '' Y)) := by
      rw [hσμ, hτ x]; exact hb
    obtain ⟨h5, h6⟩ := key _ _ hσμ (hτ x) hbτ (hqq μ x hbx hbτ)
    exact ⟨h5.trans h3.symm, h6.trans h4.symm⟩
  have e : q' = permutePair 𝒢.S P q := Prod.ext (funext fun b => (hb b).1) (funext fun b => (hb b).2)
  have hq' := hsp j h1 h2 Y hYZ hY _ hY' hon q hq q' hqq
  rcases hr with h | hr
  · -- the identity
    have hP1 : P.σ = 1 := hσ.symm.trans h
    have hid : ∀ y : Site (SequenceAverages.N0 𝒢.S), P.apply y = y := fun y => funext fun ν => by rw [apply_pos P hP, hP1]; rfl
    have hidT : P.applyT '' Y = Y := by
      have h : ∀ z : 𝒢.Tr, P.applyT z = z := fun z => funext fun ν => by rw [applyT_pos P hP, hP1]; rfl
      exact (Set.image_congr fun z _ => h z).trans (Set.image_id' Y)
    have hgen : ∀ (Y₁ : Set 𝒢.Tr) (_ : Y₁ = Y) (q₁ : PairOn (N := N) 𝒢.S Y₁),
        (∀ (μ : Fin 4) (y : Site (SequenceAverages.N0 𝒢.S)) (h₁ : (μ, y) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y₁))
          (h₂ : (μ, y) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y)), q₁.1 ⟨(μ, y), h₁⟩ = q.1 ⟨(μ, y), h₂⟩ ∧
            q₁.2 ⟨(μ, y), h₁⟩ = q.2 ⟨(μ, y), h₂⟩) → (𝒞.T j).E Y₁ q₁ (𝒢.S.ef x) = (𝒞.T j).E Y q (𝒢.S.ef x) := by
      rintro _ rfl q₁ hq₁
      rw [show q₁ = q from Prod.ext (funext fun b => (hq₁ b.1.1 b.1.2 b.2 b.2).1) (funext fun b => (hq₁ b.1.1 b.1.2 b.2 b.2).2)]
    rw [hτ x, hid x]
    refine hgen _ hidT q' fun μ y h₁ h₂ => ?_
    have key : ∀ ν y' (_ : ν = μ) (_ : y' = y) (h' : (ν, y') ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (P.applyT '' Y))),
        q'.1 ⟨(ν, y'), h'⟩ = q.1 ⟨(μ, y), h₂⟩ ∧ q'.2 ⟨(ν, y'), h'⟩ = q.2 ⟨(μ, y), h₂⟩ →
        q'.1 ⟨(μ, y), h₁⟩ = q.1 ⟨(μ, y), h₂⟩ ∧ q'.2 ⟨(μ, y), h₁⟩ = q.2 ⟨(μ, y), h₂⟩ := by
      rintro _ _ rfl rfl h' h; exact h
    have e1 : τ.σ μ = μ := by rw [h]; rfl
    have e2 : τ.map y = y := (hτ y).trans (hid y)
    exact key _ _ e1 e2 (by rw [e1, e2]; exact h₁) (hqq μ y h₂ _)
  · rw [e] at hq' ⊢
    rw [hτ x, ef_perm]
    exact (𝒞.T j).perm_covariant P hP Y hY _ ⟨hxT, hxY⟩ q hq hr.1 hr.2 hq'

variable {G : GaugeGroup N}

/-- **`thm:small-field-step`(i), the property (vi).** In a step on the torus, `Λ = 𝕋`, with one cut-off function for all bonds, let `P` be
a permutation of the coordinates and `Z` a domain at scale `n + 1`. The transport `P_*q` of a real pair `q` of the space of `Z` lies in the
space of `PZ`, and `𝐄^{(n+1)}(PZ, P_*q, z') = 𝐄^{(n+1)}(Z, q, z)`. -/
theorem new_perm_covariant (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ P : SignedPerm, (∀ μ, P.neg μ = false) → ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty →
      ∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁, 𝒢.PairReal q →
      permutePair 𝒢.S P q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (P.applyT '' Z) a₀ a₁ ∧
      ∀ z z', X.newE 𝒱 Br hBr (P.applyT '' Z) (permutePair 𝒢.S P q) z' = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₁, hγ₁, H₁⟩ := new_terms_region hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  obtain ⟨γ₂, hγ₂, H₂⟩ := old_space_map hG hGc hconn R₀ P₀ hP₀ hh hPG
  obtain ⟨cg, hcg, HP⟩ := sgoodCOn_of_plaq G hGc hN (hS R₀) hh
  refine ⟨c₀, hc₀, min γ₁ (min γ₂ cg), lt_min hγ₁ (lt_min hγ₂ hcg), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hc hγ hϱ hM hΛ hχ hRo Br hBr hQ a₀ a₁ hR P hP Z hZ hZn q hq hqr
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  -- the domain as a polymer
  obtain ⟨W, hW, hWc, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ X.ΛF ∧ (scaleGrid 𝒢.S (n + 1)).Conn W ∧ Z = X.gs W := by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S hj Z) = Z := gset_cubesIn hj hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff hj).1 ?_, conn_cubesIn hj hZ hZn, e.symm⟩
    rw [e, X.gset_ΛF, hΛ]
    exact subset_univ _
  -- the permutation as a grid map
  obtain ⟨τ, hσ, hτ⟩ := exists_permMap 𝒢.S P n hP (RetainedSmallField.fineSet 𝒢.S (X.gs W))
  have hsub' : ∀ x ∈ gfine 𝒢.S (n + 1) W, 𝒢.S.ef (τ.map x) ∈ 𝒢.Λ := fun x _ => hΛ ▸ mem_univ _
  have hpots : ∀ T : TermsCorr 𝒢 𝒢 𝒞 𝒞 τ (X.gs W), ∃ m : StepMap X X 𝒱 W, m.τ = τ := fun T =>
    ⟨{ sub := hW
       τ := τ
       sub' := hsub'
       Br_eq := rfl
       g_eq := rfl
       cut := fun μ y y' _ _ _ _ => hχ _ _
       pots := potsCorr_of_terms X 𝒱 hW τ rfl (fun _ _ _ => rfl) rfl T }, rfl⟩
  let D : ActGrid X.A X.A W :=
    { hk := rfl
      hL := rfl
      hmM := rfl
      wide := 𝒢.wide
      wide' := 𝒢.wide
      R4 := (by norm_num : 4 ≤ 27).trans 𝒢.step.sep
      R4' := (by norm_num : 4 ≤ 27).trans 𝒢.step.sep
      τ := τ
      sub := fun _ hx => X.inner.sub (X.gset_ΛF.subset (gset_mono hW hx))
      sub' := fun x hx => X.inner.sub (hsub' x hx)
      RW_ge := X.walks.1
      mw_ge := X.walks.2.1
      hΩ := 𝒢.step.empty _ (Nat.lt_succ_self _)
      hΩ' := 𝒢.step.empty _ (Nat.lt_succ_self _)
      RX_ge := X.walks.2.2.1
      RWX := X.walks.2.2.2.1
      γ_pos := X.dom.2.2.2.2.2.1
      γr_pos := X.walks.2.2.2.2 }
  obtain ⟨m, rfl⟩ := hpots (permCorr P hP τ hσ hτ (H₂ X X (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) hϱ hM rfl hRo D))
  -- the image
  have hmap : m.τ.map = P.apply := funext hτ
  have hmn : 𝒢.S.mM + (n + 1) ≤ 𝒢.S.mT + 𝒢.S.k := by have := 𝒢.S.mM_le; omega
  have hcu : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) (n + 1)) (P.applyT '' X.gs W) :=
    cubeUnion_perm P hP hZ.isCubeUnion
  have hfs : RetainedSmallField.fineSet 𝒢.S (X.gs (m.im W)) =
      RetainedSmallField.fineSet 𝒢.S (P.applyT '' X.gs W) := by
    rw [fineSet_perm 𝒢.S P, ← hmap]; exact m.D.image_gfine.symm
  have hcu' := isCubeUnion_gset (S := 𝒢.S) hj (m.im W)
  have himg : P.applyT '' X.gs W = X.gs (m.im W) :=
    (cubeUnion_sub hmn hcu hcu' hfs.ge).antisymm (cubeUnion_sub hmn hcu' hcu hfs.subset)
  have hpc : ∀ Z' (_ : P.applyT '' X.gs W = Z') (q' : PairOn (N := N) 𝒢.S Z'), HEq q' (permutePair 𝒢.S P q) →
      PairCorr 𝒢 𝒢 m.τ q q' := by
    rintro _ rfl q' he μ x h h'
    obtain rfl := eq_of_heq he
    have key : ∀ ν y (_ : ν = P.σ μ) (_ : y = P.apply x) (h' : (ν, y) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S
        (P.applyT '' X.gs W))),
        (permutePair 𝒢.S P q).1 ⟨(ν, y), h'⟩ = q.1 ⟨(μ, x), h⟩ ∧ (permutePair 𝒢.S P q).2 ⟨(ν, y), h'⟩ = q.2 ⟨(μ, x), h⟩ := by
      rintro _ _ rfl rfl h'; exact permutePair_apply 𝒢.S P hP q h h'
    exact key _ _ (by rw [hσ]) (hτ x) h'
  -- the averages of the real pair are good
  have ha0 : a₀ ≤ cg := by
    have h1 := (hR.le_gamma hBr).2
    have h3 : a₀ ≤ Br * a₀ := le_mul_of_one_le_left hR.pos₀.le hBr
    have h4 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h1, h3, h4, hR.pos₀, hR.pos₁]
  have hShS : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [𝒢.L_eq]
  have hmT2 : 2 ≤ 𝒢.S.mT := by
    have hM' : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by rw [𝒢.L_eq, 𝒢.mM_eq, 𝒢.numbers.mc_eq]; exact hM
    exact (StepMap.two_le_mM hM').trans 𝒢.S.mM_le
  have hgood : ∀ (Zz : Set 𝒢.Tr), Zz ⊆ X.gs W → ∀ (Xr : Set (Site (SequenceAverages.N0 𝒢.S))),
      Xr ⊆ RetainedSmallField.fineSet 𝒢.S Zz → ∀ x,
      SGoodCOn (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) Xr (pairConfig 𝒢.S (restrictPairTo 𝒢.S (X.gs W) Zz q)) x
        ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).toDomSeq.sc x + 1) := fun Zz hZz Xr hXr x => by
    obtain ⟨U, A', hrep⟩ := hq
    refine HP (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hShS (level_size_all 𝒢.S hmT2) hj
      (supportedConfigValue_isGField 𝒢.S G _ _ (pairReal_restrict hqr).1) hR.pos₀.le ha0 (fun μ ν x h1 h2 h3 h4 => ?_) x _
      (Nat.succ_le_succ ((walkSeq_sc_le 𝒢.S 𝔫.mw X.hmw X.hC x).trans (Nat.le_succ n)))
    by_cases hμν : μ = ν
    · subst hμν
      refine (le_of_eq ((congrArg (fun M : (Matrix (Fin N) (Fin N) ℂ)ˣ => hs ((M : Matrix (Fin N) (Fin N) ℂ) - 1))
        (LatticePaths.plaq_self _ _)).trans (by rw [Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]))).trans ?_
      have := hR.pos₀.le
      positivity
    · refine ((hrep.restrict hZz hj).plaq_bound μ ν x hμν ⟨hXr h1, hXr h2, hXr h3, hXr h4⟩).trans (le_of_eq ?_)
      congr 1
      have ha := a0_pos 𝒢.S
      show (a0 𝒢.S / sp 𝒢.S.L 𝒢.S.k (n + 1)) ^ 2 = (((𝒢.S.L : ℝ) ^ 2)⁻¹) ^ (n + 1)
      rw [WalkFamilies.sp_eq_a0 (n + 1), div_mul_cancel_right₀ ha.ne', inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hself : restrictPairTo 𝒢.S (X.gs W) (X.gs W) q = q :=
    Prod.ext (funext fun b => (restr_vals (Set.Subset.refl _) q b).1) (funext fun b => (restr_vals (Set.Subset.refl _) q b).2)
  have hG1 : m.PairGood q := Or.inr ⟨hqr, fun Z' hZ' x _ => hgood (X.gs Z') (gset_mono hZ') _ (fun y hy => (m.D.restr hZ').W.inner_sub hy) x⟩
  have hG2 : m.DetGood Br hBr q := Or.inr fun x _ => by
    have h := hgood (X.gs W) (Set.Subset.refl _) (m.ptGrid Br hBr).grid.X (fun y hy => hy) x
    rw [hself] at h
    exact h
  have hfin : ∀ Z' (_ : P.applyT '' X.gs W = Z') (_ : Z' = X.gs (m.im W)) (q' : PairOn (N := N) 𝒢.S Z'),
      HEq q' (permutePair 𝒢.S P q) → q' ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z' a₀ a₁ ∧
        ∀ z z', X.newE 𝒱 Br hBr Z' q' z' = X.newE 𝒱 Br hBr (X.gs W) q z := by
    rintro Z' hZ' rfl q' he
    obtain ⟨h1, -, h2⟩ := H₁ X X 𝒱 hc (hγ.trans (min_le_left _ _)) hϱ hM m hWc hBr hQ hR q hq q' (hpc _ hZ' q' he) hG1 hG2
    exact ⟨h1, h2⟩
  exact hfin _ rfl himg _ HEq.rfl

end WalkFamilies
end CoreLean
