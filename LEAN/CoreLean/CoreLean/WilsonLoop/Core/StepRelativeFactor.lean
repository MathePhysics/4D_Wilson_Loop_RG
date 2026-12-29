module

public import CoreLean.WilsonLoop.Core.ConstructionCredit
public import CoreLean.WilsonLoop.Core.StepComponentFactor
public import CoreLean.WilsonLoop.Core.StepNumbersBound
public import CoreLean.WilsonLoop.Core.StepRelativeCosts

/-!
# The relative factor of a component after a step

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:step-relative-factor`: the relative factor of a component `𝒳` of the region
of large fields of a term of `Tϱ_n` is at most the product of those of the components of `Z_n` in `𝒳` and of the exponential of
`-g_n f_𝒳 + C (LMR_{n+1})⁴ Q_𝒳`, with the number `Q_𝒳` of the cubes of `𝗋_{n+1}` in `𝒳`.

## Main definitions

* `CoreLean.WilsonLoop.stepCubeCost`: the number `C`.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.card_outerIn_le`: the number of the bonds of the outer variable of a component.
* `CoreLean.WilsonLoop.StepFrame.StepTermData.factor_formed_le`: `lem:step-relative-factor`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests CoreTerm Label DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The cost of a cube of a component at a step per point** (Core, the proof of `lem:step-relative-factor`): the numbers, with the bound `b` per point, the boundary
terms, the regular sums, the number of the pairs, and the Gaussian integral, with the dimension `d` of `𝔤`. -/
def stepCubeCost (b B₀ E₁ CE γ : ℝ) (d : ℕ) : ℝ :=
  81 * b + 2 * 104 ^ 4 * PolymerGrid.D7 * B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1)) + Real.log 4 + 8 * d * max 0 (Real.log (Real.sqrt (8 * Real.pi / γ)))

/-- A power of a positive number is at most the exponential of its positive logarithm. -/
theorem pow_le_exp_mul_max_log {x : ℝ} (hx : 0 < x) {m : ℕ} {M : ℝ} (hm : (m : ℝ) ≤ M) : x ^ m ≤ Real.exp (M * max 0 (Real.log x)) := by
  calc x ^ m = Real.exp (m * Real.log x) := by rw [Real.exp_nat_mul, Real.exp_log hx]
    _ ≤ _ := Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg m)).trans
      (mul_le_mul_of_nonneg_right hm (le_max_left _ _)))

namespace CoreTerm

variable {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

open Classical in
/-- **The number `N_𝒳` of the bonds of the outer variable of a component** is at most `8(LMR_{n+1})⁴ Q_𝒳`. -/
theorem card_outerIn_le (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (X : (stepLabel T Ω R Λ).largeComponents) :
    Fintype.card (OuterIn T Ω R Λ X.1) ≤ 8 * (#(compCubes (.ofCascade Ω R Λ) T.hLR X.1) * (C.L * (C.M * C.R (n + 1))) ^ 4) := by
  set 𝒳 := (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 with h𝒳
  set A := univ.filter fun e : Fin 4 × Site (C.cellNum n) ↦ (C.cells n hk.le).centre e.2 ∈ 𝒳 with hA
  set A' := univ.filter fun e : Fin 4 × Site (C.cellNum n) ↦ (C.cells n hk.le).centre (e.2 + unit _ e.1) ∈ 𝒳 with hA'
  have h1 : #A = 4 * (#(compCubes (.ofCascade Ω R Λ) T.hLR X.1) * (C.L * (C.M * C.R (n + 1))) ^ 4) := by
    rw [hA, Scales.card_filter_centre_snd_mem, h𝒳, ← unionSites_compCubes X.2, card_pointsIn_rUnion hk.le (Nat.le_succ n), Nat.add_sub_cancel_left, pow_one]
  have h2 : #A' ≤ #A := card_le_card_of_injOn (fun e ↦ (e.1, e.2 + unit _ e.1)) (fun e he ↦ mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 he)).2⟩))
    fun e _ e' _ h ↦ by
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
      dsimp only at h3 h4
      rw [h3] at h4
      exact Prod.ext h3 (add_right_cancel h4)
  have h3 : Fintype.card (OuterIn T Ω R Λ X.1) ≤ #(A ∪ A') := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun u ↦ C.bondOfUnitBond n hk _ u.1) (fun u _ ↦ mem_coe.2 ?_) fun u _ u' _ h ↦ Subtype.ext (Scales.bondOfUnitBond_injective h)
    have h4 := mem_unionSites_compAt (stepSite_mem_Z T hΛ (.inr (.inr u.1)))
    rw [show (stepLabel T Ω R Λ).compAt _ = X.1 from u.2] at h4
    simp only [stepSite] at h4
    split_ifs at h4
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h4⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h4⟩)
  have h4 := card_union_le A A'
  omega

/-- **The number `S_𝒳` of the cubes of `𝗌_{n+1}` in a component** is at most `M⁴ Q_𝒳`. -/
theorem card_sCubes_le (Y : Finset (C.r (n + 1) hk).Idx) [DecidablePred fun e : (C.s (n + 1) hk).Idx ↦ sCube hk e ∈ Y] :
    #(univ.filter fun e : (C.s (n + 1) hk).Idx ↦ sCube hk e ∈ Y) ≤ #Y * C.M ^ 4 := by
  classical
  have h1 : (univ.filter fun e : (C.s (n + 1) hk).Idx ↦ sCube hk e ∈ Y) ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Y := fun e he ↦
    mem_refine.2 (mem_filter.1 he).2
  refine (card_le_card h1).trans ?_
  rw [card_refine (C.s_side_dvd_r hk)]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_of_le_mul ?_) 4)
  rw [C.r_side, C.s_side, mul_assoc C.M, mul_comm C.M]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos C.L_pos (pow_pos C.L_pos C.eM₂))

end CoreTerm

namespace StepFrame.StepTermData

variable {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k} {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n}
  {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)
  {Q : LocalisedBackgroundConstants} {c₀ Cα δ γ₀ C₄ η A₀ A₁ rσ : ℝ} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k}

/-- **The costs of a component at a step** (Core, the proof of `lem:step-relative-factor`): the costs of the numbers, of the boundary terms, and of the cells are those of the old components in it, with
a multiple of the number of its cubes. -/
theorem costs_formed_le {op : ℕ → ROperationParams} {E₁ β' CE b : ℝ} (hB₀ : 0 ≤ Φ.c.B₀) (hE₁ : 0 ≤ E₁)
    (hcoef : ∀ i ≤ n + 1, 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ≤ CE)
    (hb0 : 0 ≤ b) (hb : ∀ (q : (C.s (n + 1) hk).Idx) (Ω' Λ' : Finset (Site C.size)),
      |stepNumber Φ.c Φ.s.g K.𝔫.F.γr hk q Ω' Λ' - stepNumber Φ.c Φ.s.g K.𝔫.F.γr hk q univ univ| ≤
        b * #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites q)))
    (b₁ : ℝ) (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) :
    (d.formed b₁).1.numbersCost Φ.c Φ.s.g op K.𝔫.F.γr ((C.pi (n + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).unionSites X.1) +
        (d.formed b₁).1.boundaryCost Φ.c ((C.pi (n + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).unionSites X.1) +
          (d.formed b₁).1.cellCost Φ.c ((C.pi (n + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).unionSites X.1) E₁ β' Φ.s.ĝ ≤
      ∑ Z : OldIn d.T p.region p.R p.newΛ X.1, (t.1.numbersCost Φ.c Φ.s.g op K.𝔫.F.γr ((C.pi n t.1.label.ord_le).unionSites Z.1.1) + t.1.boundaryCost Φ.c ((C.pi n t.1.label.ord_le).unionSites Z.1.1) +
          t.1.cellCost Φ.c ((C.pi n t.1.label.ord_le).unionSites Z.1.1) E₁ β' Φ.s.ĝ) +
        (81 * b + 2 * 104 ^ 4 * PolymerGrid.D7 * Φ.c.B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1))) * ((C.L * (C.M * C.R (n + 1)) : ℕ) : ℝ) ^ 4 * #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) := by
  obtain ⟨q, hq⟩ : ∃ q, q = #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = C.L * (C.M * C.R (n + 1)) := ⟨_, rfl⟩
  have hN := d.isRegionStep.newΛ_eq
  have h1 := numbersCost_step_le (hΛ := hN) (w := d.weights) (hF := d.measurable_F) (𝒜 := d.𝒜) (hS := d.measurableSet_S) (op := op) hb0 hb X
  have h2 := boundaryCost_step_le (hΛ := hN) (w := d.weights) (hF := d.measurable_F) (𝒜 := d.𝒜) (hS := d.measurableSet_S) hB₀ X
  have h3 := cellCost_step_le (hΛ := hN) (w := d.weights) (hF := d.measurable_F) (𝒜 := d.𝒜) (hS := d.measurableSet_S) (β' := β') hE₁ hcoef X
  have hM1 : 1 ≤ C.M := pow_pos C.L_pos C.eM
  have hL1 : 1 ≤ C.L := C.L_pos
  -- the powers of the scales
  have hMR : C.M * C.R (n + 1) ≤ W := hW ▸ Nat.le_mul_of_pos_left _ hL1
  have w1 : ((C.R (n + 1) : ℕ) : ℝ) ^ 4 ≤ (W : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ hM1).trans hMR)) 4
  have w2 : ((C.M * C.R (n + 1) : ℕ) : ℝ) ^ 4 ≤ (W : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hMR) 4
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hD7 := PolymerGrid.D7_pos.le
  -- the costs of the cubes
  have e1 : b * (3 ^ 4 * q * (C.M * C.R (n + 1)) ^ 4 : ℕ) ≤ 81 * b * (W : ℝ) ^ 4 * q := by
    have h := mul_le_mul_of_nonneg_left w2 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 81) hb0) hq0)
    push_cast at h ⊢
    linarith only [h]
  have e2 : 2 * 104 ^ 4 * PolymerGrid.D7 * Φ.c.B₀ * ((C.R (n + 1) : ℝ) ^ 4 * (5 ^ 4 * q : ℕ)) ≤ 2 * 104 ^ 4 * PolymerGrid.D7 * Φ.c.B₀ * 5 ^ 4 * (W : ℝ) ^ 4 * q := by
    have h := mul_le_mul_of_nonneg_left w1 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 104 ^ 4 * 5 ^ 4) hD7) hB₀) hq0)
    push_cast at h ⊢
    linarith only [h]
  have e3 : E₁ * (2 * (CE + 1) * (q * W ^ 4 : ℕ)) = E₁ * (2 * (CE + 1)) * (W : ℝ) ^ 4 * q := by
    push_cast
    ring
  rw [← hW, ← hq]
  rw [← hq] at h1 h2 h3
  rw [← hW] at h3
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [e1, e2, e3]

open Classical in
/-- **The relative factor after a step** (Core, `lem:step-relative-factor`), with the cost `C (LMR_{n+1})⁴` of a cube of the component. -/
theorem factor_formed_le [ConnectedSpace G.carrier] {op : ℕ → ROperationParams} {E₁ β' CE b : ℝ}
    (num : FailedTestNumbers Φ.c Q c₀ Cα δ γ₀ C₄ (op n).aStar η n) (hγ₀ : 0 ≤ γ₀) (hstar : (op (n + 1)).aStar = (op n).aStar)
    (hη : Φ.c.historyTests.newDataConstant d.T.ε ≤ η) (hL : 28 ≤ C.L)
    (ht : t.1.IsDensityTerm Φ.c D Φ.Sp) (hrσ : IsHaarDensityRadius Φ.c.historyTests.cubeTest.hG rσ) (hg0 : 0 < Φ.s.g n) (hgε : Φ.s.g n ≤ (Φ.c.ε n).toReal)
    (hε : (Φ.c.ε n).toReal ≤ min Φ.c.r (2 * rσ / Real.pi)) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hB₃ : 0 < Φ.c.minimiser.B₃) (hK₁ : 0 ≤ Φ.K₁)
    (hϑ0 : 0 ≤ Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) (hϑ : Φ.s.ϑ n = A₁ / A₀ * (Φ.c.ε n).toReal) (hε2 : (Φ.c.ε n).toReal / 2 ≤ (Φ.c.ε (n + 1)).toReal)
    (hgain : 0 ≤ stepGain C Φ.c.historyTests.cubeTest.hG
      (stepFactorConst N A₀ A₁ Φ.c.minimiser.B₃ γ₀ (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) Φ.K₁) (Φ.s.g n) (Φ.c.ε n).toReal (Φ.s.ϑ n) n)
    (hB₀ : 0 ≤ Φ.c.B₀) (hE₁ : 0 ≤ E₁)
    (hcoef : ∀ i ≤ n + 1, 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ≤ CE)
    (hb0 : 0 ≤ b) (hb : ∀ (q : (C.s (n + 1) hk).Idx) (Ω' Λ' : Finset (Site C.size)),
      |stepNumber Φ.c Φ.s.g K.𝔫.F.γr hk q Ω' Λ' - stepNumber Φ.c Φ.s.g K.𝔫.F.γr hk q univ univ| ≤
        b * #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites q)))
    (b₁ : ℝ) (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) :
    Φ.factor op K heM₁ E₁ β' (d.formed b₁) X ≤
      (∏ Z : OldIn d.T p.region p.R p.newΛ X.1, Φ.factor op K heM₁ E₁ β' t Z.1) *
        ENNReal.ofReal (Real.exp (-(stepGain C Φ.c.historyTests.cubeTest.hG
          (stepFactorConst N A₀ A₁ Φ.c.minimiser.B₃ γ₀ (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) Φ.K₁) (Φ.s.g n) (Φ.c.ε n).toReal (Φ.s.ϑ n) n *
            d.failures X) +
          stepCubeCost b Φ.c.B₀ E₁ CE (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM)
            (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG)) * (C.L * (C.M * C.R (n + 1)) : ℕ) ^ 4 *
              #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1))) := by
  set γ := WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM with hγd
  set dG := Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) with hdG
  set gf := stepGain C Φ.c.historyTests.cubeTest.hG (stepFactorConst N A₀ A₁ Φ.c.minimiser.B₃ γ₀ γ Φ.K₁) (Φ.s.g n) (Φ.c.ε n).toReal (Φ.s.ϑ n) n with hgf
  set q := #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) with hq
  set W := C.L * (C.M * C.R (n + 1)) with hW
  have hmass := d.componentMass_formed_le (heM₁ := heM₁) num hγ₀ hη hL ht hrσ hg0 hgε hε hA₀ hA₁ hB₃ hK₁ hϑ0 hϑc hϑ hε2 hgain (op (n + 1)) (op n) b₁ X
  have hN := d.isRegionStep.newΛ_eq
  have hR : 1 ≤ C.R (n + 1) := Nat.pos_of_ne_zero fun h ↦ by
    have h' := d.T.hLR
    rw [h, mul_zero] at h'
    omega
  have hM1 : 1 ≤ C.M := pow_pos C.L_pos C.eM
  have hL1 : 1 ≤ C.L := C.L_pos
  -- the powers of the scales
  have hMR : C.M * C.R (n + 1) ≤ W := Nat.le_mul_of_pos_left _ hL1
  have w3 : ((C.M : ℕ) : ℝ) ^ 4 ≤ (W : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 ((Nat.le_mul_of_pos_right _ hR).trans hMR)) 4
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  set mx := max 0 (Real.log (Real.sqrt (8 * Real.pi / γ))) with hmx
  have hmx0 : 0 ≤ mx := le_max_left _ _
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  -- the number of the pairs
  have e4 : (4 : ℝ≥0∞) ^ #(univ.filter fun e : (C.s (n + 1) hk).Idx ↦ sCube hk e ∈ compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ≤
      ENNReal.ofReal (Real.exp (Real.log 4 * (W : ℝ) ^ 4 * q)) := by
    have h : ((#(univ.filter fun e : (C.s (n + 1) hk).Idx ↦ sCube hk e ∈ compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) : ℕ) : ℝ) ≤ (W : ℝ) ^ 4 * q := by
      refine (Nat.cast_le.2 (card_sCubes_le _)).trans ?_
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right w3 hq0
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (4 : ℝ) ^ _ = Real.exp (_ * Real.log 4) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.2 (by
        have h' := mul_le_mul_of_nonneg_right h hlog4
        linarith only [h'])
  -- the Gaussian integral
  have e5 : ENNReal.ofReal (Real.sqrt (8 * Real.pi / γ) ^ (dG * Fintype.card (OuterIn d.T p.region p.R p.newΛ X.1))) ≤
      ENNReal.ofReal (Real.exp (8 * dG * mx * (W : ℝ) ^ 4 * q)) := by
    refine ENNReal.ofReal_le_ofReal ((pow_le_exp_mul_max_log (M := 8 * dG * (W : ℝ) ^ 4 * q) (Real.sqrt_pos.2 (div_pos (mul_pos (by norm_num) Real.pi_pos) (WalkFamilies.gammaGap_pos _ _ _))) ?_).trans
      (le_of_eq (congrArg Real.exp (by rw [hmx]; ring))))
    have h : ((dG * Fintype.card (OuterIn d.T p.region p.R p.newΛ X.1) : ℕ) : ℝ) ≤ (dG * (8 * (q * W ^ 4)) : ℕ) :=
      Nat.cast_le.2 (Nat.mul_le_mul_left dG (card_outerIn_le (T := d.T) (Ω := p.region) (R := p.R) hN X))
    push_cast at h ⊢
    linarith only [h]
  -- the product
  have hU : ∀ x y : ℝ, ENNReal.ofReal (Real.exp (x + y)) = ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp y) := fun x y ↦ by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hP : ∀ x : OldIn d.T p.region p.R p.newΛ X.1 → ℝ, ENNReal.ofReal (Real.exp (∑ Z, x Z)) = ∏ Z, ENNReal.ofReal (Real.exp (x Z)) := fun x ↦ by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun Z _ ↦ (Real.exp_pos _).le]
  set zs : OldIn d.T p.region p.R p.newΛ X.1 → Finset (Site C.size) := fun Z ↦ (C.pi n t.1.label.ord_le).unionSites Z.1.1 with hzs
  set aZ : OldIn d.T p.region p.R p.newΛ X.1 → ℝ := fun Z ↦
    t.1.numbersCost Φ.c Φ.s.g op K.𝔫.F.γr (zs Z) + t.1.boundaryCost Φ.c (zs Z) + t.1.cellCost Φ.c (zs Z) E₁ β' Φ.s.ĝ with haZ
  set cK := (81 * b + 2 * 104 ^ 4 * PolymerGrid.D7 * Φ.c.B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1))) * (W : ℝ) ^ 4 * q with hcK
  have hcost := d.costs_formed_le (op := op) hB₀ hE₁ hcoef hb0 hb b₁ X
  have hfac : (∏ Z : OldIn d.T p.region p.R p.newΛ X.1, Φ.factor op K heM₁ E₁ β' t Z.1) =
      (∏ Z, ENNReal.ofReal (Real.exp (aZ Z))) * ∏ Z : OldIn d.T p.region p.R p.newΛ X.1, t.1.componentMass Φ.c Φ.Sp t.2 (op n) heM₁ (2 * (op n).aStar) Φ.s.g Z.1 :=
    prod_mul_distrib
  rw [hfac, ← hP]
  have hmass' := hmass.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl e4) e5) le_rfl)
  rw [← hstar] at hmass'
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hcost)) hmass').trans (le_of_eq ?_)
  have hsum : -(gf * d.failures X) + stepCubeCost b Φ.c.B₀ E₁ CE γ dG * (W : ℝ) ^ 4 * q =
      cK + Real.log 4 * (W : ℝ) ^ 4 * q + 8 * dG * mx * (W : ℝ) ^ 4 * q + -(gf * d.failures X) := by
    rw [hcK, stepCubeCost]
    ring
  rw [hsum, hU, hU, hU, hU, hstar]
  ring

end StepFrame.StepTermData

end CoreLean.WilsonLoop

end

end
