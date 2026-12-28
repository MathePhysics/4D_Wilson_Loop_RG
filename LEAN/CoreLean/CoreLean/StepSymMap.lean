module

public import CoreLean.StepSymCov

@[expose] public section

/-! # The translations and the permutations as maps of a step on the torus

BALABAN_CORE.tex, `prop:activity-locality` with `def:grid-maps`: for a step on the torus, `Λ = 𝕋`, whose old terms have classes of pairs carried by the symmetries, a
translation by a vector of `Ma_{n+1}ℤ⁴`, on a small set, and a permutation of the coordinates are maps of the step to itself: the old terms correspond by the
properties (v) and (vi) of `def:regular-terms`, and with them the potentials.

* `exists_symMap`: a symmetry of the lattice under which the old terms are covariant.
* `exists_transStepMap`, `exists_permStepMap`: the translations and the permutations. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **A symmetry `r` of the lattice is a map of a step on the torus to itself**, if the old terms take the same values at the pairs of the classes and at their
transports in the classes, and the classes are carried by the symmetry. -/
theorem exists_symMap (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, W ⊆ X.ΛF →
      ∀ (g : LatSym 𝒢.S) (τ : GridMap 𝒢.S 𝒢.S n (gfine 𝒢.S (n + 1) W)), τ.σ = g.σ → (∀ x, τ.map x = g.e x) →
      (∀ j ≤ n, ∀ Y, IsLocDomain 𝒢.S j Y → IsLocDomain 𝒢.S j (g.E '' Y)) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ X.gs W, IsLocDomain 𝒢.S j Y → ∀ p ∈ (𝒞.T j).dom.set Y, ∃ V B, PairSpaceRep 𝒢.Q j Y α₀ α₁ α₀ p V B ∧ (p, V) ∈ (𝒞.T j).dom.over Y ∧
        ∀ B', PairSpaceRep 𝒢.Q j (g.E '' Y) α₀ α₁ α₀ (g.pair p) (g.real V) B' → (g.pair p, g.real V) ∈ (𝒞.T j).dom.over (g.E '' Y)) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ X.gs W, IsLocDomain 𝒢.S j Y → ∀ x ∈ RetainedSmallField.fineSet 𝒢.S Y, 𝒢.S.ef x ∈ 𝒢.S.TL j →
        ∀ p V, (p, V) ∈ (𝒞.T j).dom.over Y → (g.pair p, g.real V) ∈ (𝒞.T j).dom.over (g.E '' Y) → g.σ = 1 ∨ 𝒢.PairReal p →
          (𝒞.T j).E (g.E '' Y) (g.pair p) (𝒢.S.ef (g.e x)) = (𝒞.T j).E Y p (𝒢.S.ef x)) →
      ∃ m : StepMap X X 𝒱 W, m.τ = τ := by
  obtain ⟨γ₂, hγ₂, H₂⟩ := old_rep_map hG hGc hconn R₀ P₀ hP₀ hh hPG
  refine ⟨γ₂, hγ₂, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hγ hϱ hM hΛ hχ hRo W hW g τ hσ hτ hloc hover hE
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
      sub' := fun x _ => X.inner.sub (hΛ ▸ mem_univ _)
      RW_ge := X.walks.1
      mw_ge := X.walks.2.1
      hΩ := 𝒢.step.empty _ (Nat.lt_succ_self _)
      hΩ' := 𝒢.step.empty _ (Nat.lt_succ_self _)
      RX_ge := X.walks.2.2.1
      RWX := X.walks.2.2.2.1
      γ_pos := X.dom.2.2.2.2.2.1
      γr_pos := X.walks.2.2.2.2 }
  have hmn : ∀ j ≤ n, 𝒢.S.mM + j ≤ 𝒢.S.mT + 𝒢.S.k := fun j h => by have := 𝒢.S.mM_le; have := 𝒢.step.lt_k; omega
  have heq : ∀ j ≤ n, ∀ {Y Y' : Set 𝒢.Tr}, IsLocDomain 𝒢.S j Y → IsLocDomain 𝒢.S j Y' →
      RetainedSmallField.fineSet 𝒢.S Y = RetainedSmallField.fineSet 𝒢.S Y' → Y = Y' := fun j h Y Y' hY hY' e =>
    (cubeUnion_sub (hmn j h) hY.isCubeUnion hY'.isCubeUnion e.subset).antisymm (cubeUnion_sub (hmn j h) hY'.isCubeUnion hY.isCubeUnion e.ge)
  have hT : TermsCorr 𝒢 𝒢 𝒞 𝒞 τ (X.gs W) := by
    intro j h1 h2 Y hYW hY Y' hY' hon x hxY hxT p hp p' hpp hr
    obtain rfl : Y' = g.E '' Y := heq j h2 hY' (hloc j h2 Y hY) (hon.symm.trans (g.image_fine τ hτ))
    obtain rfl := (pairCorr_iff g τ hσ hτ p p').1 hpp
    obtain ⟨V, B, hB, hV, hV'⟩ := hover j h1 h2 Y hYW hY p hp
    obtain ⟨B', hB'⟩ := H₂ X X hγ hϱ hM rfl hRo D j h1 h2 Y hYW hY (g.E '' Y) (hloc j h2 Y hY) (g.image_fine τ hτ) p V B hB (g.pair p) (g.real V)
      ((pairCorr_iff g τ hσ hτ p _).2 rfl) ((realCorr_iff (hG := hG) g τ hσ hτ V _).2 rfl)
    rw [hτ x]
    exact hE j h1 h2 Y hYW hY x hxY hxT p V hV (hV' B' hB') (hσ ▸ hr)
  exact ⟨{ sub := hW
           τ := τ
           sub' := fun x _ => hΛ ▸ mem_univ _
           Br_eq := rfl
           g_eq := rfl
           cut := fun _ _ _ _ _ _ _ => hχ _ _
           pots := potsCorr_of_terms X 𝒱 hW τ rfl (fun _ _ _ => rfl) rfl hT }, rfl⟩

/-- **The translations by vectors of `Ma_{n+1}ℤ⁴`** are maps of a step on the torus to itself on the small sets. -/
theorem exists_transStepMap (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, W ⊆ X.ΛF → SmallLift 𝒢.S (X.gs W) →
      ∀ t : Site (SequenceAverages.N0 𝒢.S), Blocks.InLat 𝒢.S.L (𝒢.S.mM + (n + 1)) t →
      (∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ X.gs W, IsLocDomain 𝒢.S j Y → ∀ p ∈ (𝒞.T j).dom.set Y, ∃ V B, PairSpaceRep 𝒢.Q j Y α₀ α₁ α₀ p V B ∧ (p, V) ∈ (𝒞.T j).dom.over Y ∧
        ∀ B', PairSpaceRep 𝒢.Q j ((transSym 𝒢.S t).E '' Y) α₀ α₁ α₀ ((transSym 𝒢.S t).pair p) ((transSym 𝒢.S t).real V) B' → ((transSym 𝒢.S t).pair p, (transSym 𝒢.S t).real V) ∈ (𝒞.T j).dom.over ((transSym 𝒢.S t).E '' Y)) →
      ∃ m : StepMap X X 𝒱 W, m.τ.σ = 1 ∧ ∀ x, m.τ.map x = x + t := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_symMap hG hGc hconn R₀ P₀ hP₀ hh hPG
  refine ⟨γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hγ hϱ hM hΛ hχ hRo W hW hsm t ht hover
  obtain ⟨τ, hσ, hτ⟩ := exists_transMap 𝒢.S 𝒢.step.lt_k (isCubeUnion_gset (S := 𝒢.S) 𝒢.step.lt_k W) hsm ht
  have htj : ∀ j ≤ n + 1, Blocks.InLat 𝒢.S.L (𝒢.S.mM + j) t := fun j h μ => isMul_of_dvd (pow_dvd_pow _ (Nat.add_le_add_left h _)) (ht μ)
  obtain ⟨c, s, hs, hsub⟩ := hsm
  obtain ⟨m, hm⟩ := H X 𝒱 hγ hϱ hM hΛ hχ hRo hW (transSym 𝒢.S t) τ hσ hτ
    (fun j h Y hY => isLocDomain_trans (htj j (h.trans (Nat.le_succ n))) hY) hover
    (fun j h1 h2 Y hYZ hY x hx hxT p V hp hp' _ => by
      have h := (𝒞.T j).grid_covariant t (htj j (h2.trans (Nat.le_succ n))) Y hY ⟨c, s, hs, hYZ.trans hsub⟩ (𝒢.S.ef x) ⟨hxT, hx⟩ p V hp hp'
      rw [← SFBounds.ef_add] at h
      exact h)
  exact ⟨m, by rw [hm]; exact hσ, by rw [hm]; exact hτ⟩

/-- **The permutations of the coordinates**, other than the identity, are maps of a step on the torus to itself. -/
theorem exists_permStepMap (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, W ⊆ X.ΛF → ∀ (P : SignedPerm) (hP : ∀ μ, P.neg μ = false), P.σ ≠ 1 →
      (∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ X.gs W, IsLocDomain 𝒢.S j Y → ∀ p ∈ (𝒞.T j).dom.set Y, ∃ V B, PairSpaceRep 𝒢.Q j Y α₀ α₁ α₀ p V B ∧ (p, V) ∈ (𝒞.T j).dom.over Y ∧
        ∀ B', PairSpaceRep 𝒢.Q j ((permSym 𝒢.S P hP).E '' Y) α₀ α₁ α₀ ((permSym 𝒢.S P hP).pair p) ((permSym 𝒢.S P hP).real V) B' → ((permSym 𝒢.S P hP).pair p, (permSym 𝒢.S P hP).real V) ∈ (𝒞.T j).dom.over ((permSym 𝒢.S P hP).E '' Y)) →
      ∃ m : StepMap X X 𝒱 W, m.τ.σ = P.σ ∧ ∀ x, m.τ.map x = P.apply x := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_symMap hG hGc hconn R₀ P₀ hP₀ hh hPG
  refine ⟨γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hγ hϱ hM hΛ hχ hRo W hW P hP h1σ hover
  obtain ⟨τ, hσ, hτ⟩ := exists_permMap 𝒢.S P n hP (gfine 𝒢.S (n + 1) W)
  have e : ∀ {Y : Set 𝒢.Tr} (p : PairOn (N := N) 𝒢.S Y) V, permutePair 𝒢.S P p = (permSym 𝒢.S P hP).pair p ∧
      permuteReal 𝒢.S P V = (permSym 𝒢.S P hP).real V := fun p V => ⟨(permSym_pair P hP p V).1.symm, (permSym_pair P hP p V).2.symm⟩
  obtain ⟨m, hm⟩ := H X 𝒱 hγ hϱ hM hΛ hχ hRo hW (permSym 𝒢.S P hP) τ hσ hτ (fun j _ Y hY => isLocDomain_perm P hP hY) hover
    (fun j h1 h2 Y hYZ hY x hx hxT p V hp hp' hr => by
      have hr' := hr.resolve_left h1σ
      have h := (𝒞.T j).perm_covariant P hP Y hY (𝒢.S.ef x) ⟨hxT, hx⟩ p V hp hr'.1 hr'.2 (by rw [(e p V).1, (e p V).2]; exact hp')
      rw [(e p V).1, ← ef_perm] at h
      exact h)
  exact ⟨m, by rw [hm]; exact hσ, by rw [hm]; exact hτ⟩

end WalkFamilies
end CoreLean

end
