module

public import CoreLean.GridGoodReal
public import CoreLean.OldTermsAdd
public import CoreLean.PairSymmetry
public import CoreLean.StepNewTermsGrid
public import CoreLean.StepSchwarz
public import CoreLean.StepGridCov
public import CoreLean.StepPermCov

@[expose] public section

/-! # The covariance of the new terms under the translations and the permutations

BALABAN_CORE.tex, `thm:small-field-step`(i), (ii), the properties (v) and (vi), and the steps on these properties in the proof of `thm:collected-step`. Let
the pair `q`, with a gauge field `U`, and its transport `r_*q`, with `r_*U`, be arguments of the classes of the old terms. The construction at `q` reads the
old terms at moved pairs over the restrictions of `q`, and the moved pairs over the restrictions of `r_*q` are their transports. So the construction at `q` is
the same for the old terms on the restricted classes of the pairs whose transports belong to the classes (`TermDomain.pull`), and for these the old terms
correspond under `r`.

* `region_corr`: the terms of two settings with corresponding old terms, along a grid map, at a real pair if the directions are permuted.
* `new_sym_covariant`: **the new terms are covariant** under a symmetry under which the old terms are.
* `new_grid_covariant`, `new_perm_covariant`: the translations by vectors of `Ma_{n+1}ℤ⁴`, and the permutations of the coordinates. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-! ### The symmetries -/

/-- A translation of the torus as a symmetry of the lattice. -/
def transSym (S : SeqDom) (t : Site (SequenceAverages.N0 S)) : LatSym S where
  σ := 1
  e := { toFun := fun x => x + t, invFun := fun y => y - t, left_inv := fun x => add_sub_cancel_right x t, right_inv := fun y => sub_add_cancel y t }
  E := fun z => z + S.ef t
  E_inj := fun _ _ h => add_right_cancel h
  ef := fun x => SFBounds.ef_add S x t
  e_ofs := fun x w => add_right_comm x _ t

/-- A permutation of the coordinates as a symmetry of the lattice. -/
def permSym (S : SeqDom) (P : SignedPerm) (hP : ∀ μ, P.neg μ = false) : LatSym S where
  σ := P.σ
  e := { toFun := P.apply, invFun := P.inv, left_inv := P.inv_apply', right_inv := P.apply_inv' }
  E := P.applyT
  E_inj := fun _ _ h => P.applyT_inj' h
  ef := fun x => ef_perm S P x
  e_ofs := fun x w => funext fun ν => by
    show P.apply (ofs x w) ν = P.apply x ν + ((w (P.σ.symm ν) : ℤ) : ZMod _)
    rw [apply_pos P hP, apply_pos P hP]
    rfl

theorem isLocDomain_trans {S : SeqDom} {j : ℕ} {t : Site (SequenceAverages.N0 S)} (ht : Blocks.InLat S.L (S.mM + j) t) {X : Set (Tor (ellT S.L S.mT))}
    (hX : IsLocDomain S j X) : IsLocDomain S j ((fun z => z + S.ef t) '' X) :=
  isLocDomain_image 1 (fun z w => dist_add_right z w _) (fun y => ⟨y - S.ef t, sub_add_cancel y _⟩) (fun c hc ν => by
    obtain ⟨r, hr⟩ := hc ν
    obtain ⟨r', hr'⟩ := (mem_lat_of_inLat S (m := S.mM) (n := j) ht : S.ef t ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j)) ν
    refine ⟨r + r', ?_⟩
    show c ν + S.ef t ν = _
    rw [hr, hr', ← AddCircle.coe_add]
    congr 1
    push_cast
    ring) (fun c μ => add_right_comm c _ _) hX

theorem isLocDomain_perm {S : SeqDom} {j : ℕ} (P : SignedPerm) (hP : ∀ μ, P.neg μ = false) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X) :
    IsLocDomain S j (P.applyT '' X) :=
  isLocDomain_image P.σ (dist_applyT P hP) (fun y => ⟨fun μ => y (P.σ μ), funext fun ν => by rw [applyT_pos P hP, Equiv.apply_symm_apply]⟩)
    (fun c hc ν => by rw [applyT_pos P hP]; exact hc _) (fun c μ => funext fun ν => by
      rw [applyT_pos P hP]
      show c (P.σ.symm ν) + wallVec S _ μ (P.σ.symm ν) = P.applyT c ν + wallVec S _ (P.σ μ) ν
      rw [applyT_pos P hP]
      congr 1
      unfold wallVec
      by_cases h : ν = P.σ μ
      · subst h; rw [Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (by rw [← e, Equiv.apply_symm_apply])]) hX

theorem permSym_pair {S : SeqDom} (P : SignedPerm) (hP : ∀ μ, P.neg μ = false) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    (U : SupportedConfig S (RetainedSmallField.fineSet S X) N) :
    (permSym S P hP).pair q = permutePair S P q ∧ (permSym S P hP).real U = permuteReal S P U := by
  have h1 : ∀ V : Config N (SequenceAverages.N0 S), P.config 0 V = (permSym S P hP).cfg V := fun V => funext fun ν => funext fun y => by
    unfold SignedPerm.config
    rw [hP]
    show V (P.σ.symm ν) (P.inv (y - 0)) = V (P.σ.symm ν) (P.inv y)
    rw [sub_zero]
  have h2 : ∀ (V : Config N (SequenceAverages.N0 S)) A, P.form V A = (permSym S P hP).cfg A := fun V A => funext fun ν => funext fun y => by
    unfold SignedPerm.form
    rw [hP]
    rfl
  unfold permutePair permuteReal
  rw [h1, h2, h1]
  exact ⟨rfl, rfl⟩

section Corr

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))}
  (g : LatSym 𝒢.S) (τ : GridMap 𝒢.S 𝒢.S n X₀) (hσ : τ.σ = g.σ) (hτ : ∀ x, τ.map x = g.e x) {Y : Set 𝒢.Tr}

include hσ hτ in
theorem pairCorr_iff (p : PairOn (N := N) 𝒢.S Y) (p' : PairOn (N := N) 𝒢.S (g.E '' Y)) : PairCorr 𝒢 𝒢 τ p p' ↔ p' = g.pair p := by
  have key : ∀ (μ : Fin 4) (x : Site (SequenceAverages.N0 𝒢.S)) (b : Fin 4 × Site (SequenceAverages.N0 𝒢.S)) (_ : b = (g.σ μ, g.e x)) (hb hb'),
      p'.1 ⟨b, hb⟩ = p'.1 ⟨(g.σ μ, g.e x), hb'⟩ ∧ p'.2 ⟨b, hb⟩ = p'.2 ⟨(g.σ μ, g.e x), hb'⟩ := by
    rintro μ x _ rfl hb hb'; exact ⟨rfl, rfl⟩
  have e : ∀ μ x, (τ.σ μ, τ.map x) = (g.σ μ, g.e x) := fun μ x => Prod.ext (by rw [hσ]) (hτ x)
  constructor
  · intro h
    refine Prod.ext (funext (g.bond_cases fun μ x hx => ?_)) (funext (g.bond_cases fun μ x hx => ?_))
    · have hb : (τ.σ μ, τ.map x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (g.E '' Y)) := (e μ x).symm ▸ g.mem_bond.2 hx
      exact ((key μ x _ (e μ x) hb _).1.symm.trans (h μ x hx hb).1).trans (g.pair_fst p hx).symm
    · have hb : (τ.σ μ, τ.map x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (g.E '' Y)) := (e μ x).symm ▸ g.mem_bond.2 hx
      exact ((key μ x _ (e μ x) hb _).2.symm.trans (h μ x hx hb).2).trans (g.pair_snd p hx).symm
  · rintro rfl μ x hx hb
    exact ⟨(key μ x _ (e μ x) hb (g.mem_bond.2 hx)).1.trans (g.pair_fst p hx), (key μ x _ (e μ x) hb (g.mem_bond.2 hx)).2.trans (g.pair_snd p hx)⟩

include hσ hτ in
theorem realCorr_iff (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) N) (U' : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (g.E '' Y)) N) :
    RealCorr 𝒢 𝒢 τ U U' ↔ U' = g.real U := by
  have h := pairCorr_iff (hG := hG) g τ hσ hτ (Y := Y) (U, 0) (U', 0)
  have h0 : g.pair (U, (0 : XBonds 𝒢.S Y → Matrix (Fin N) (Fin N) ℂ)) = (g.real U, 0) :=
    Prod.ext rfl (funext (g.bond_cases fun μ x hx => g.pair_snd _ hx))
  rw [h0] at h
  exact ⟨fun hU => congrArg Prod.fst (h.1 fun μ x hx hb => ⟨hU μ x hx hb, rfl⟩), fun hU μ x hx hb => (h.2 (by rw [hU]) μ x hx hb).1⟩

theorem pair_restrict {Z : Set 𝒢.Tr} (q : PairOn (N := N) 𝒢.S Z) (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N) :
    g.pair (restrictPairTo 𝒢.S Z Y q) = restrictPairTo 𝒢.S (g.E '' Z) (g.E '' Y) (g.pair q) ∧
      g.real (restrictRealTo 𝒢.S Z Y U) = restrictRealTo 𝒢.S (g.E '' Z) (g.E '' Y) (g.real U) :=
  ⟨Prod.ext (funext (g.bond_cases fun μ x h => (g.pair_fst _ h).trans (g.value_pair q μ x).symm))
    (funext (g.bond_cases fun μ x h => (g.pair_snd _ h).trans (g.value_second q μ x).symm)),
    funext (g.bond_cases fun μ x h => (g.cfg_apply _ μ x).trans ((LatSym.value_restrict _ h).trans (g.value_real U μ x).symm))⟩

end Corr

/-- Smaller radii. -/
theorem FluctStep.SpaceRadii.anti {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
    {X : FluctStep 𝔫 𝒢 𝒞} {Br a₀ a₁ b₀ b₁ : ℝ} (hBr : 1 ≤ Br) (h : X.SpaceRadii Br a₀ a₁) (h0 : 0 < b₀) (h1 : 0 < b₁) (h2 : b₀ ≤ a₀) (h3 : b₁ ≤ a₁) :
    X.SpaceRadii Br b₀ b₁ where
  pos₀ := h0
  pos₁ := h1
  sum := (add_le_add (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hBr)) h3).trans h.sum
  seven := by have := h.seven; linarith only [this, h2]
  three := by have := h.three; linarith only [this, h3]
  five := by
    have hM : 0 ≤ (R₀.L : ℝ) ^ mM := by positivity
    rcases le_total 0 𝔫.C₁₈ with hC | hC
    · exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num) hC) hM)).trans h.five
    · have h4 : 5 * 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM * b₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hC]) hM) h0.le
      have h5 : 0 ≤ (R₀.L : ℝ) * α₁ := by have := h.three; have := h.pos₁; linarith only [h.three, h.pos₁]
      exact h4.trans (nonneg_of_mul_nonneg_right h5 (by exact_mod_cast R₀.Lpos))

/-- **The terms of a second setting** (`thm:small-field-step`(ii)): `new_terms_region` for a grid map of a domain `Z` onto a domain
`Z' ⊂ Λ'` with corresponding old terms, at a real pair if the directions are permuted. -/
theorem region_corr (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 𝒢' 𝒞')
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢'.Q.Br = 𝒢.Q.Br → 𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) → (∀ b b', X'.cut.χ b' = X.cut.χ b) →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → Z ⊆ 𝒢.Λ →
      ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (RetainedSmallField.fineSet 𝒢.S Z)) (Z' : Set 𝒢'.Tr), IsLocDomain 𝒢'.S (n + 1) Z' →
      Z' ⊆ 𝒢'.Λ → MapsOnto 𝒢 𝒢' τ Z Z' → TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Z →
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T Z q U → τ.σ = 1 ∨ 𝒢.PairReal q →
      ∀ q' : PairOn (N := N) 𝒢'.S Z', PairCorr 𝒢 𝒢' τ q q' → ArgsCarried 𝒞' τ Z' q U →
        q' ∈ pairSpace₂ (𝒢'.Q.withBr Br hBr) (n + 1) Z' a₀ a₁ ∧
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ Z), X.newE 𝒱 Br hBr Z q z = X'.stepSum 𝒱 Br hBr Z' q' ∧
        ∀ z z', X'.newE 𝒱 Br hBr Z' q' z' = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := new_terms_region hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  obtain ⟨cg, hcg, HP⟩ := sgoodCOn_of_plaq G hGc hN (hS R₀) hh
  refine ⟨c₀, hc₀, min γ₀ cg, lt_min hγ₀ hcg, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒢' 𝒞 𝒞' X X' 𝒱 hc hγ hϱ hM hQ' hg hβ hχ Br hBr hBrQ a₀ a₁ hR Z hZ hZn hZΛ
    τ Z' hZ' hZΛ' hon hT q U A' hrep ha hqr q' hqq hca
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hj' : n + 1 ≤ 𝒢'.S.k := 𝒢'.step.lt_k
  obtain ⟨W, hW, hWc, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ X.ΛF ∧ (scaleGrid 𝒢.S (n + 1)).Conn W ∧ Z = X.gs W := by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S hj Z) = Z := gset_cubesIn hj hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff hj).1 ?_, conn_cubesIn hj hZ hZn, e.symm⟩
    rw [e, X.gset_ΛF]
    exact hZΛ
  obtain ⟨m, rfl⟩ : ∃ m : StepMap X X' 𝒱 W, m.τ = τ :=
    ⟨{ sub := hW
       τ := τ
       sub' := fun x hx => hZΛ' (hon.subset ⟨x, hx, rfl⟩)
       Br_eq := hQ'
       g_eq := hg
       cut := fun μ y y' _ _ _ _ => hχ _ _
       pots := potsCorr_of_terms X 𝒱 hW τ hg hβ hQ' hT }, rfl⟩
  -- the averages of a real pair are good
  have hgood : m.PairGood q ∧ m.DetGood Br hBr q := by
    rcases hqr with hσ | hqr
    · exact ⟨Or.inl hσ, Or.inl hσ⟩
    have ha0 : a₀ ≤ cg := by
      have h1 := (hR.le_gamma hBr).2
      have h3 : a₀ ≤ Br * a₀ := le_mul_of_one_le_left hR.pos₀.le hBr
      have h4 := hγ.trans (min_le_right _ _)
      linarith only [h1, h3, h4, hR.pos₀, hR.pos₁]
    have hShS : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [𝒢.L_eq]
    have hmT2 : 2 ≤ 𝒢.S.mT := by
      have hM' : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by rw [𝒢.L_eq, 𝒢.mM_eq, 𝒢.numbers.mc_eq]; exact hM
      exact (StepMap.two_le_mM hM').trans 𝒢.S.mM_le
    have hgood : ∀ (Zz : Set 𝒢.Tr), Zz ⊆ X.gs W → ∀ (Xr : Set (Site (SequenceAverages.N0 𝒢.S))),
        Xr ⊆ RetainedSmallField.fineSet 𝒢.S Zz → ∀ x,
        SGoodCOn (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) Xr (pairConfig 𝒢.S (restrictPairTo 𝒢.S (X.gs W) Zz q)) x
          ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).toDomSeq.sc x + 1) := fun Zz hZz Xr hXr x => by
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
    exact ⟨Or.inr ⟨hqr, fun Z' hZ' x _ => hgood (X.gs Z') (gset_mono hZ') _ (fun y hy => (m.D.restr hZ').W.inner_sub hy) x⟩,
      Or.inr fun x _ => by
        have h := hgood (X.gs W) (Set.Subset.refl _) (m.ptGrid Br hBr).grid.X (fun y hy => hy) x
        rw [hself] at h
        exact h⟩
  -- the image is `Z'`
  have himg : X'.gs (m.im W) = Z' := by
    have hU := isCubeUnion_gset (S := 𝒢'.S) hj' (m.im W)
    have hmn : 𝒢'.S.mM + (n + 1) ≤ 𝒢'.S.mT + 𝒢'.S.k := by have := 𝒢'.S.mM_le; omega
    have h1 : RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im W)) = RetainedSmallField.fineSet 𝒢'.S Z' := m.D.image_gfine.symm.trans hon
    exact (cubeUnion_sub hmn hU hZ'.isCubeUnion h1.subset).antisymm (cubeUnion_sub hmn hZ'.isCubeUnion hU h1.ge)
  have key : ∀ Z₁ : Set 𝒢'.Tr, Z₁ = X'.gs (m.im W) → ∀ q₁ : PairOn (N := N) 𝒢'.S Z₁, PairCorr 𝒢 𝒢' m.τ q q₁ → ArgsCarried 𝒞' m.τ Z₁ q U →
      q₁ ∈ pairSpace₂ (𝒢'.Q.withBr Br hBr) (n + 1) Z₁ a₀ a₁ ∧
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ X.gs W), X.newE 𝒱 Br hBr (X.gs W) q z = X'.stepSum 𝒱 Br hBr Z₁ q₁ ∧
      ∀ z z', X'.newE 𝒱 Br hBr Z₁ q₁ z' = X.newE 𝒱 Br hBr (X.gs W) q z := by
    rintro _ rfl q₁ hq₁ hca₁
    exact H X X' 𝒱 hc (hγ.trans (min_le_left _ _)) hϱ hM m hWc hBr hBrQ hR q U A' hrep ha q₁ hq₁ hca₁ hgood.1 hgood.2
  exact key Z' himg.symm q' hqq hca

/-- **The new terms depend on the terms of the old families and not on their classes of pairs**: two families of couplings with the same numbers and with the
same terms on the class of the first give the same new terms at a pair whose restrictions are arguments of both classes. -/
theorem new_eq_of_terms (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 𝒢 𝒞')
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → (∀ b b', X'.cut.χ b' = X.cut.χ b) → 𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ Y, ∀ p ∈ (𝒞.T j).dom.set Y, ∀ z, (𝒞'.T j).E Y p z = (𝒞.T j).E Y p z) →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' →
      PairArgs 𝒢.OD 𝒞.T Z q U → PairArgs 𝒢.OD 𝒞'.T Z q U → ∀ z, X'.newE 𝒱 Br hBr Z q z = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₁, hγ₁, H₁⟩ := region_corr hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, γ₁, hγ₁, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 𝒞' X X' 𝒱 hc hγ hϱ hM hΛ hχ hg hβ hE Br hBr hQ a₀ a₁ hR Z hZ hZn q U A' hrep ha ha' z
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hZΛ : ∀ Z : Set 𝒢.Tr, Z ⊆ 𝒢.Λ := fun Z => hΛ ▸ subset_univ Z
  have hmn : ∀ j ≤ n, 𝒢.S.mM + j ≤ 𝒢.S.mT + 𝒢.S.k := fun j h => by have := 𝒢.S.mM_le; omega
  have heq : ∀ j ≤ n, ∀ {Y Y' : Set 𝒢.Tr}, IsLocDomain 𝒢.S j Y → IsLocDomain 𝒢.S j Y' →
      RetainedSmallField.fineSet 𝒢.S Y = RetainedSmallField.fineSet 𝒢.S Y' → Y = Y' := fun j h Y Y' hY hY' e =>
    (cubeUnion_sub (hmn j h) hY.isCubeUnion hY'.isCubeUnion e.subset).antisymm (cubeUnion_sub (hmn j h) hY'.isCubeUnion hY.isCubeUnion e.ge)
  obtain ⟨τ₀, hσ₀, hτ₀⟩ := exists_permMap 𝒢.S (⟨1, fun _ => false⟩ : SignedPerm) n (fun _ => rfl) (RetainedSmallField.fineSet 𝒢.S Z)
  have hid : ∀ x, τ₀.map x = x := fun x => (hτ₀ x).trans (funext fun ν => by rw [apply_pos _ fun _ => rfl]; rfl)
  have himg : ∀ Y : Set 𝒢.Tr, τ₀.map '' RetainedSmallField.fineSet 𝒢.S Y = RetainedSmallField.fineSet 𝒢.S Y := fun Y =>
    (image_congr fun x _ => hid x).trans (image_id' _)
  have hσ₁ : ∀ μ, τ₀.σ μ = μ := fun μ => by rw [hσ₀]; rfl
  have hval : ∀ {Y : Set 𝒢.Tr} (p p' : PairOn (N := N) 𝒢.S Y), PairCorr 𝒢 𝒢 τ₀ p p' ↔ p' = p := fun {Y} p p' => by
    have key : ∀ (b c : Fin 4 × Site (SequenceAverages.N0 𝒢.S)) (_ : b = c) (hb : b ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y))
        (hc : c ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y)), p'.1 ⟨b, hb⟩ = p'.1 ⟨c, hc⟩ ∧ p'.2 ⟨b, hb⟩ = p'.2 ⟨c, hc⟩ := by
      rintro b _ rfl _ _; exact ⟨rfl, rfl⟩
    have e : ∀ μ x, (τ₀.σ μ, τ₀.map x) = (μ, x) := fun μ x => Prod.ext (hσ₁ μ) (hid x)
    constructor
    · intro h
      refine Prod.ext (funext fun ⟨⟨μ, x⟩, hx⟩ => ?_) (funext fun ⟨⟨μ, x⟩, hx⟩ => ?_)
      · have hb : (τ₀.σ μ, τ₀.map x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) := (e μ x).symm ▸ hx
        exact (key _ _ (e μ x) hb hx).1.symm.trans (h μ x hx hb).1
      · have hb : (τ₀.σ μ, τ₀.map x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) := (e μ x).symm ▸ hx
        exact (key _ _ (e μ x) hb hx).2.symm.trans (h μ x hx hb).2
    · rintro rfl μ x hx hb
      exact key _ _ (e μ x) hb hx
  have hvalR : ∀ {Y : Set 𝒢.Tr} (V V' : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) N), RealCorr 𝒢 𝒢 τ₀ V V' → V' = V := fun V V' h =>
    congrArg Prod.fst ((hval (V, 0) (V', 0)).1 fun μ x hx hb => ⟨h μ x hx hb, rfl⟩)
  exact (H₁ X X' 𝒱 hc hγ hϱ hM rfl hg hβ hχ hBr hQ hR Z hZ hZn (hZΛ Z) τ₀ Z hZ (hZΛ _) (himg Z)
    (fun j h1 h2 Y hYZ hY Y' hY' hon x hxY hxT p hp p' hpp hr => by
      obtain rfl : Y' = Y := heq j h2 hY' hY (hon.symm.trans (himg Y))
      obtain rfl := (hval p p').1 hpp
      rw [hid x]
      exact hE j h1 h2 _ _ hp _) q U A' hrep ha (Or.inl hσ₀) q ((hval q q).2 rfl)
    fun q' U' hq hU j Y z hm hYZ => by
      obtain rfl := (hval q q').1 hq
      obtain rfl := hvalR U U' hU
      exact ha' j Y z hm hYZ).2.2 z z

/-- **The new terms are covariant under a symmetry `r` of the lattice** in a step on the torus, `Λ = 𝕋`, with one cut-off function for all bonds. Let the
grids of the scales up to `n + 1` be carried to themselves, and let the transport of the background be an argument of the classes of the old terms. If the
pair `q`, with the gauge field `U`, is a representative over the domain `Z` and an argument on it, its transport is an argument on the domains in `rZ`, and the
old terms take the same values at the pairs of the classes and at their transports in the classes, then `𝐄^{(n+1)}(rZ, r_*q, ·) = 𝐄^{(n+1)}(Z, q, ·)`. For a
permutation of the directions this holds at the real pairs. -/
theorem new_sym_covariant (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty →
      ∀ (g : LatSym 𝒢.S) (τ : GridMap 𝒢.S 𝒢.S n (RetainedSmallField.fineSet 𝒢.S Z)), τ.σ = g.σ → (∀ x, τ.map x = g.e x) →
      (∀ j ≤ n + 1, ∀ Y, IsLocDomain 𝒢.S j Y → IsLocDomain 𝒢.S j (g.E '' Y)) →
      (∀ j Y, IsLocDomain 𝒢.S j Y → (g.pair (currentPair 𝒢.S hG Y 𝒢.D.U), g.real (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) 𝒢.D.U)) ∈
        (𝒞.T j).dom.arg (g.E '' Y)) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ Z, IsLocDomain 𝒢.S j Y → ∀ x ∈ RetainedSmallField.fineSet 𝒢.S Y, 𝒢.S.ef x ∈ 𝒢.S.TL j →
        ∀ p V, (p, V) ∈ (𝒞.T j).dom.over Y → (g.pair p, g.real V) ∈ (𝒞.T j).dom.over (g.E '' Y) → g.σ = 1 ∨ 𝒢.PairReal p →
          (𝒞.T j).E (g.E '' Y) (g.pair p) (𝒢.S.ef (g.e x)) = (𝒞.T j).E Y p (𝒢.S.ef x)) →
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T Z q U →
      (∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ g.E '' Z, IsLocDomain 𝒢.S j Y →
        (restrictPairTo 𝒢.S (g.E '' Z) Y (g.pair q), restrictRealTo 𝒢.S (g.E '' Z) Y (g.real U)) ∈ (𝒞.T j).dom.arg Y) →
      g.σ = 1 ∨ 𝒢.PairReal q →
      g.pair q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (g.E '' Z) a₀ a₁ ∧
        ∀ z z', X.newE 𝒱 Br hBr (g.E '' Z) (g.pair q) z' = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₁, hγ₁, H₁⟩ := region_corr hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  obtain ⟨γ₂, hγ₂, H₂⟩ := old_rep_map hG hGc hconn R₀ P₀ hP₀ hh hPG
  obtain ⟨c₃, hc₃, γ₃, hγ₃, H₃⟩ := new_eq_of_terms hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨min c₀ c₃, lt_min hc₀ hc₃, min (min γ₁ γ₂) γ₃, lt_min (lt_min hγ₁ hγ₂) hγ₃, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hc hγ hϱ hM hΛ hχ hRo Br hBr hQ a₀ a₁ hR Z hZ hZn g τ hσ hτ hloc hbg hE q U A' hrep
    ha ha' hqr
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hγ1 := (hγ.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hZΛ : ∀ Z : Set 𝒢.Tr, Z ⊆ 𝒢.Λ := fun Z => hΛ ▸ subset_univ Z
  -- the representatives and the bounds of the fields are carried on the domains in `Z`
  obtain ⟨W, hW, hWe⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ X.ΛF ∧ X.gs W = Z := by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S hj Z) = Z := gset_cubesIn hj hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff hj).1 ?_, e⟩
    rw [e, X.gset_ΛF]
    exact hZΛ Z
  have hrp : ∀ j, 1 ≤ j → j ≤ n → ∀ Y, IsLocDomain 𝒢.S j Y → Y ⊆ Z → ∀ b₀ b₁, 0 < b₀ → 0 < b₁ → b₀ ≤ α₀ → b₁ ≤ α₁ →
      ∀ (p : PairOn (N := N) 𝒢.S Y) V B, PairSpaceRep 𝒢.Q j Y b₀ b₁ b₀ p V B →
        ∃ B', PairSpaceRep 𝒢.Q j (g.E '' Y) b₀ b₁ b₀ (g.pair p) (g.real V) B' := by
    subst hWe
    intro j h1 h2 Y hY hYZ b₀ b₁ hb₀ hb₁ hb₀' hb₁' p V B hB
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
    exact H₂ X X ((hγ.trans (min_le_left _ _)).trans (min_le_right _ _)) hϱ hM rfl (hRo.anti 𝒢.Q.one_le_Br hb₀ hb₁ hb₀' hb₁') D j h1 h2 Y hYZ hY (g.E '' Y)
      (hloc j (h2.trans (Nat.le_succ n)) Y hY) (g.image_fine τ hτ) p V B hB (g.pair p) (g.real V) ((pairCorr_iff g τ hσ hτ p _).2 rfl)
      ((realCorr_iff (hG := hG) g τ hσ hτ V _).2 rfl)
  have hN1 := StepGrid.four_lt 𝒢 𝒢.step.lt_k
  have hN7 : 7 ≤ SequenceAverages.N0 𝒢.S := by omega
  have hNj : ∀ j ≤ n, 4 * (𝒢.S.L ^ j + 2) < SequenceAverages.N0 𝒢.S := fun j h =>
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.pow_le_pow_right 𝒢.S.Lpos (h.trans (Nat.le_succ n))) 2)).trans_lt hN1
  -- the restricted classes
  have hex : ∀ j, ∃ 𝔡 : TermDomain 𝒢.Q j α₀ α₁, (∀ Y, 𝔡.set Y ⊆ (𝒞.T j).dom.set Y) ∧ (∀ Y, 𝔡.over Y ⊆ (𝒞.T j).dom.over Y) ∧
      (∀ Y, ∀ p ∈ (𝒞.T j).dom.arg Y, (1 ≤ j → j ≤ n → IsLocDomain 𝒢.S j Y → Y ⊆ Z → (g.pair p.1, g.real p.2) ∈ (𝒞.T j).dom.arg (g.E '' Y)) →
        p ∈ 𝔡.arg Y) ∧
      (1 ≤ j → j ≤ n → ∀ Y, IsLocDomain 𝒢.S j Y → Y ⊆ Z → ∀ p ∈ 𝔡.set Y,
        ∃ V, (p, V) ∈ (𝒞.T j).dom.over Y ∧ (g.pair p, g.real V) ∈ (𝒞.T j).dom.over (g.E '' Y)) := fun j => by
    by_cases h : 1 ≤ j ∧ j ≤ n
    · have hlj := hloc j (h.2.trans (Nat.le_succ n))
      exact ⟨(𝒞.T j).dom.pull g (fun Y => IsLocDomain 𝒢.S j Y ∧ Y ⊆ Z) hRo.pos₀ hRo.pos₁ (fun Y hY => hlj Y hY.1)
        (fun Y hY => hrp j h.1 h.2 Y hY.1 hY.2)
        (fun Y hY V b A hA => g.fieldBounds τ hσ hτ (preimage_mono hY.2) hY.1.isCubeUnion (hlj Y hY.1).isCubeUnion hN7 (hNj j h.2) (g.value_real V) hA)
        (fun Y hY V ψ => ⟨g.sup0 τ hτ ψ, g.holder0 τ hσ hτ (preimage_mono hY.2) hY.1.isCubeUnion (hlj Y hY.1).isCubeUnion hN7 (hNj j h.2)
          (g.value_real V) _ ψ⟩),
        fun Y p hp => hp.1, fun Y p hp => hp.1, fun Y p hp h2 => ⟨hp, fun hY => h2 h.1 h.2 hY.1 hY.2⟩, fun _ _ Y hY hYZ p hp => hp.2 ⟨hY, hYZ⟩⟩
    · exact ⟨(𝒞.T j).dom, fun _ => subset_rfl, fun _ => subset_rfl, fun _ _ hp _ => hp, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose 𝔡 hs ho harg hset using hex
  let 𝒞₁ : StepCouplings ρ 𝒢 α₀ α₁ E₀ := 𝒞.onDom 𝔡 hs ho
  let X₁ : FluctStep 𝔫 𝒢 𝒞₁ := X.withC 𝒞₁ rfl fun j Y z hm => harg j Y _ (X.bgArgs j Y z hm) fun _ _ hY _ => hbg j Y hY
  have hR₁ : X₁.SpaceRadii Br a₀ a₁ := ⟨hR.pos₀, hR.pos₁, hR.sum, hR.seven, hR.three, hR.five⟩
  have ha₁ : PairArgs 𝒢.OD 𝒞₁.T Z q U := fun j Y z hm hYZ => harg j Y _ (ha j Y z hm hYZ) fun h1 h2 hY _ => by
    rw [(pair_restrict (hG := hG) g q U).1, (pair_restrict (hG := hG) g q U).2]
    exact ha' j h1 h2 _ (image_mono hYZ) (hloc j (h2.trans (Nat.le_succ n)) Y hY)
  have hmn : ∀ j ≤ n, 𝒢.S.mM + j ≤ 𝒢.S.mT + 𝒢.S.k := fun j h => by have := 𝒢.S.mM_le; omega
  have heq : ∀ j ≤ n, ∀ {Y Y' : Set 𝒢.Tr}, IsLocDomain 𝒢.S j Y → IsLocDomain 𝒢.S j Y' →
      RetainedSmallField.fineSet 𝒢.S Y = RetainedSmallField.fineSet 𝒢.S Y' → Y = Y' := fun j h Y Y' hY hY' e =>
    (cubeUnion_sub (hmn j h) hY.isCubeUnion hY'.isCubeUnion e.subset).antisymm (cubeUnion_sub (hmn j h) hY'.isCubeUnion hY.isCubeUnion e.ge)
  -- the symmetry carries the restricted classes to the classes
  have h1 := H₁ X₁ X 𝒱 (hc.trans (min_le_left _ _)) hγ1 hϱ hM rfl rfl (fun _ _ _ => rfl) (fun b b' => hχ b' b) hBr hQ hR₁ Z hZ hZn (hZΛ Z) τ (g.E '' Z)
    (hloc (n + 1) le_rfl Z hZ) (hZΛ _) (g.image_fine τ hτ) (fun j h1 h2 Y hYZ hY Y' hY' hon x hxY hxT p hp p' hpp hr => by
      obtain rfl : Y' = g.E '' Y := heq j h2 hY' (hloc j (h2.trans (Nat.le_succ n)) Y hY) (hon.symm.trans (g.image_fine τ hτ))
      obtain rfl := (pairCorr_iff g τ hσ hτ p p').1 hpp
      obtain ⟨V, hV, hV'⟩ := hset j h1 h2 Y hY hYZ p hp
      rw [hτ x]
      exact hE j h1 h2 Y hYZ hY x hxY hxT p V hV hV' (hσ ▸ hr)) q U A' hrep ha₁ (hσ.symm ▸ hqr) (g.pair q) ((pairCorr_iff g τ hσ hτ q _).2 rfl)
    fun q' U' hq hU j Y z hm hYZ => by
      obtain rfl := (pairCorr_iff g τ hσ hτ q q').1 hq
      obtain rfl := (realCorr_iff (hG := hG) g τ hσ hτ U U').1 hU
      exact ha' j hm.1 hm.2.1 Y hYZ hm.2.2.2.1
  -- the restricted family has the same terms
  have h2 := H₃ X₁ X 𝒱 (hc.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _)) hϱ hM hΛ (fun b b' => hχ b' b) rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) hBr hQ hR₁ Z hZ hZn
    q U A' hrep ha₁ ha
  exact ⟨h1.1, fun z z' => (h1.2.2 z z').trans (h2 z).symm⟩

/-- **The property (v) of the new terms**: the covariance under the translations by the vectors of `Ma_{n+1}ℤ⁴`, on the domains with a lift in a cube of
a side of less than `½ℓ_𝕋`. -/
theorem new_grid_covariant (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ t : Site (SequenceAverages.N0 𝒢.S), Blocks.InLat 𝒢.S.L (𝒢.S.mM + (n + 1)) t →
      ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → SmallLift 𝒢.S Z →
      (∀ j Y, IsLocDomain 𝒢.S j Y → (translatePair 𝒢.S t (currentPair 𝒢.S hG Y 𝒢.D.U),
        translateReal 𝒢.S t (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) 𝒢.D.U)) ∈ (𝒞.T j).dom.arg ((fun z => z + 𝒢.S.ef t) '' Y)) →
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T Z q U →
      (∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ (fun z => z + 𝒢.S.ef t) '' Z, IsLocDomain 𝒢.S j Y →
        (restrictPairTo 𝒢.S ((fun z => z + 𝒢.S.ef t) '' Z) Y (translatePair 𝒢.S t q), restrictRealTo 𝒢.S ((fun z => z + 𝒢.S.ef t) '' Z) Y (translateReal 𝒢.S t U)) ∈ (𝒞.T j).dom.arg Y) →
      translatePair 𝒢.S t q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) ((fun z => z + 𝒢.S.ef t) '' Z) a₀ a₁ ∧
        ∀ z z', X.newE 𝒱 Br hBr ((fun z => z + 𝒢.S.ef t) '' Z) (translatePair 𝒢.S t q) z' = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := new_sym_covariant hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hc hγ hϱ hM hΛ hχ hRo Br hBr hQ a₀ a₁ hR t ht Z hZ hZn hsm hbg q U A' hrep ha ha'
  obtain ⟨τ, hσ, hτ⟩ := exists_transMap 𝒢.S 𝒢.step.lt_k hZ.isCubeUnion hsm ht
  have htj : ∀ j ≤ n + 1, Blocks.InLat 𝒢.S.L (𝒢.S.mM + j) t := fun j h μ => isMul_of_dvd (pow_dvd_pow _ (Nat.add_le_add_left h _)) (ht μ)
  obtain ⟨c, s, hs, hsub⟩ := hsm
  exact H X 𝒱 hc hγ hϱ hM hΛ hχ hRo hBr hQ hR Z hZ hZn (transSym 𝒢.S t) τ hσ hτ (fun j h Y hY => isLocDomain_trans (htj j h) hY) hbg
    (fun j h1 h2 Y hYZ hY x hx hxT p V hp hp' _ => by
      have h := (𝒞.T j).grid_covariant t (htj j (h2.trans (Nat.le_succ n))) Y hY ⟨c, s, hs, hYZ.trans hsub⟩ (𝒢.S.ef x) ⟨hxT, hx⟩ p V hp hp'
      rw [← SFBounds.ef_add] at h
      exact h) q U A' hrep ha ha' (Or.inl rfl)

/-- **The property (vi) of the new terms**: the covariance under the permutations of the coordinates, at the real pairs. -/
theorem new_perm_covariant (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ (P : SignedPerm) (_ : ∀ μ, P.neg μ = false), ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty →
      (∀ j Y, IsLocDomain 𝒢.S j Y → (permutePair 𝒢.S P (currentPair 𝒢.S hG Y 𝒢.D.U),
        permuteReal 𝒢.S P (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) 𝒢.D.U)) ∈ (𝒞.T j).dom.arg (P.applyT '' Y)) →
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T Z q U →
      (∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ P.applyT '' Z, IsLocDomain 𝒢.S j Y →
        (restrictPairTo 𝒢.S (P.applyT '' Z) Y (permutePair 𝒢.S P q), restrictRealTo 𝒢.S (P.applyT '' Z) Y (permuteReal 𝒢.S P U)) ∈ (𝒞.T j).dom.arg Y) →
      𝒢.PairReal q →
      permutePair 𝒢.S P q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (P.applyT '' Z) a₀ a₁ ∧
        ∀ z z', X.newE 𝒱 Br hBr (P.applyT '' Z) (permutePair 𝒢.S P q) z' = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := new_sym_covariant hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hc hγ hϱ hM hΛ hχ hRo Br hBr hQ a₀ a₁ hR P hP Z hZ hZn hbg q U A' hrep ha ha' hqr
  by_cases h1σ : P.σ = 1
  · -- the identity
    have hT : P.applyT '' Z = Z := (image_congr fun z _ => funext fun ν => by rw [applyT_pos P hP, h1σ]; rfl).trans (image_id' _)
    have hinv : ∀ y : Site (SequenceAverages.N0 𝒢.S), P.inv y = y := fun y => by
      have h := P.inv_apply' y
      rwa [show P.apply y = y from funext fun ν => by rw [apply_pos P hP, h1σ]; rfl] at h
    have hV : P.config 0 (pairConfig 𝒢.S q) = pairConfig 𝒢.S q := funext fun ν => funext fun y => by
      have hy : P.inv (y - 0) = y := (sub_zero y).symm ▸ hinv y
      unfold SignedPerm.config
      rw [hP, hy, h1σ]
      rfl
    have hA : P.form (pairConfig 𝒢.S q) (formValue 𝒢.S Z q.2) = formValue 𝒢.S Z q.2 := funext fun ν => funext fun y => by
      unfold SignedPerm.form
      rw [hP, hinv y, h1σ]
      rfl
    have hself : restrictPairTo 𝒢.S Z Z q = q :=
      Prod.ext (funext fun b => (restr_vals (Set.Subset.refl _) q b).1) (funext fun b => (restr_vals (Set.Subset.refl _) q b).2)
    have key : ∀ Z' (_ : Z' = Z), restrictPair 𝒢.S Z' (pairConfig 𝒢.S q) (formValue 𝒢.S Z q.2) ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z' a₀ a₁ ∧
        ∀ z z', X.newE 𝒱 Br hBr Z' (restrictPair 𝒢.S Z' (pairConfig 𝒢.S q) (formValue 𝒢.S Z q.2)) z' = X.newE 𝒱 Br hBr Z q z := by
      rintro _ rfl
      rw [show restrictPair 𝒢.S _ (pairConfig 𝒢.S q) (formValue 𝒢.S _ q.2) = q from hself]
      exact ⟨⟨U, A', hrep⟩, fun _ _ => rfl⟩
    unfold permutePair
    rw [hV, hA]
    exact key _ hT
  obtain ⟨τ, hσ, hτ⟩ := exists_permMap 𝒢.S P n hP (RetainedSmallField.fineSet 𝒢.S Z)
  have e : ∀ {Y : Set 𝒢.Tr} (p : PairOn (N := N) 𝒢.S Y) V, permutePair 𝒢.S P p = (permSym 𝒢.S P hP).pair p ∧
      permuteReal 𝒢.S P V = (permSym 𝒢.S P hP).real V := fun p V => ⟨(permSym_pair P hP p V).1.symm, (permSym_pair P hP p V).2.symm⟩
  rw [(e q U).1]
  refine H X 𝒱 hc hγ hϱ hM hΛ hχ hRo hBr hQ hR Z hZ hZn (permSym 𝒢.S P hP) τ hσ hτ (fun j _ Y hY => isLocDomain_perm P hP hY) (fun j Y hY => ?_)
    (fun j h1 h2 Y hYZ hY x hx hxT p V hp hp' hr => ?_) q U A' hrep ha (fun j h1 h2 Y hYZ hY => ?_) (Or.inr hqr)
  · have h := hbg j Y hY
    have h' := e (currentPair 𝒢.S hG Y 𝒢.D.U) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) 𝒢.D.U)
    rw [h'.1, h'.2] at h
    exact h
  · have hr' := hr.resolve_left h1σ
    have h := (𝒞.T j).perm_covariant P hP Y hY (𝒢.S.ef x) ⟨hxT, hx⟩ p V hp hr'.1 hr'.2 (by rw [(e p V).1, (e p V).2]; exact hp')
    rw [(e p V).1, ← ef_perm] at h
    exact h
  · have h := ha' j h1 h2 Y hYZ hY
    rw [(e q U).1, (e q U).2] at h
    exact h

end WalkFamilies
end CoreLean

end
