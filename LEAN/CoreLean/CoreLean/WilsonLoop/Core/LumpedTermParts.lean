module

public import CoreLean.WilsonLoop.Core.BoundarySumNear
public import CoreLean.WilsonLoop.Core.ChainRelics
public import CoreLean.WilsonLoop.Core.LumpedTerm
public import CoreLean.WilsonLoop.Core.StageSumReal
public import CoreLean.WilsonLoop.Core.StepNumbersAdmissible

/-!
# The parts of the lumped term at a real pair

Core (`BALABAN_CORE.tex`), the proofs of `prop:lumped-real` and `lem:component-cost`: the bounds of the boundary terms, of the relic terms, and of the gauge fixings of the stages in the lumped term of a component.

* `CoreTerm.two_mul_norm_boundaryPartIn_le`: twice the boundary terms in the body are at most `𝖡_n(X)`.
* `CoreTerm.exp_re_relicPartIn_le`: the relic terms of the old region at real arguments are at most their numbers `Ĉ`.
* `Label.IsSmallOld.re_stageGaugeLog_le`: the gauge fixings of the stages at real data.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- **The boundary terms in the body of `X`** (Core, the proof of `prop:lumped-real`, "The terms attached to `Z`"): if the arguments of those which count in the body lie in their domains, twice the modulus of their sum is at most `𝖡_n(X)`. -/
theorem two_mul_norm_boundaryPartIn_le (ht : t.IsDensityTerm c D Sp) (hc : t.HasCountableBoundaryTerms) (hB : 0 ≤ c.B₀) (hκ : kappaC + 1 ≤ c.κ) {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X)
    {a : ℂ} {hG : G.LieInput} {U : Config N C.size} {F : ScaleForms N C.size} {p : t.Pending} {h : ScaleForms N C.size}
    (hU : ∀ j : Fin n, ∀ Y ∈ t.label.boundaryDomains j, t.label.readingSet j.2 Y ((t.bFamily j).support Y) ⊆ t.label.bodyDomain X 0 → (PairOn.ofCurrent a hG _ U, 1, fun i : Fin (j + 1) ↦ h (i + 1)) ∈ (t.bFamily j).domain Y F p) :
    2 * ‖t.action.boundaryPartIn t.label a hG (t.label.bodyDomain X 0) U F p h‖ ≤ t.boundaryCost c ((C.pi n t.label.ord_le).unionSites X) := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx → ℝ, b = fun j Y ↦ ‖(t.bFamily j) Y (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)‖ := ⟨_, rfl⟩
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮 : ∀ j : Fin n, Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx),
    𝒮 = fun j ↦ (t.label.boundaryDomains j).filter fun Y ↦ t.label.readingSet j.2 Y ((t.bFamily j).support Y) ⊆ t.label.bodyDomain X 0 ∧ ¬ (t.bFamily j).VanishesAt Y := ⟨_, rfl⟩
  have hmem : ∀ j, ∀ Y ∈ 𝒮 j, Y ∈ t.label.boundaryDomains j ∧ t.label.readingSet j.2 Y ((t.bFamily j).support Y) ⊆ t.label.bodyDomain X 0 ∧ ¬ (t.bFamily j).VanishesAt Y := fun j Y hY ↦ mem_filter.1 (h𝒮 ▸ hY)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) (sum_boundary_le_boundaryCost hc c hB hX (𝒮 := 𝒮) (b := b) (fun j Y hY ↦ ?_) fun j Y hY ↦ ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans ?_)
    refine (sum_subset (s₁ := 𝒮 j) (fun Y hY ↦ mem_filter.2 ⟨(hmem j Y hY).1, (hmem j Y hY).2.1⟩) fun Y hY hY' ↦ ?_).ge.trans (le_of_eq (sum_congr rfl fun Y _ ↦ by rw [hb]))
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    refine norm_eq_zero.2 (by_contra fun h0 ↦ hY' ?_)
    rw [h𝒮]
    exact mem_filter.2 ⟨h1, h2, fun hv ↦ h0 (hv F p _ (hU j Y h1 h2))⟩
  · obtain ⟨h1, h2, h3⟩ := hmem j Y hY
    exact ⟨h1, h3, ((CubeSystem.unionSites_subset_scaleSet _ _ Y).trans subset_union_left).trans h2⟩
  · obtain ⟨h1, h2, -⟩ := hmem j Y hY
    obtain ⟨ρ, h3, -⟩ := ht.boundary j
    rw [hb]
    refine (h3.norm_le Y h1 F p _ (hU j Y h1 h2)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hκ) ((C.pi (j + 1) (t.label.succ_le_k j)).linSize_nonneg Y)

omit [NeZero N] in
/-- **The relic terms of the old region at real arguments** (Core, the proof of `prop:lumped-real`, "The terms attached to `Z`"): if the arguments of the relic terms of the regions in `X` are real and lie in their domains, at a field of the history set of the term, the
exponential of the real part of their sum is at most the product of the numbers `e^Ĉ`. -/
theorem exp_re_relicPartIn_le {f : t.ComponentForm} (X : t.label.largeComponents) {x : t.Field} (hx : x ∈ t.history) {a : ℂ} {hG : G.LieInput} {U : Config N C.size} {h : ScaleForms N C.size}
    (hU : ∀ r (hr : r ∈ t.label.relics), r.2 ⊆ (C.pi n t.label.ord_le).unionSites X.1 → (PairOn.ofCurrent a hG _ U, 1, fun i : Fin r.1 ↦ h (i + 1)) ∈ t.relicArguments Sp r hr (t.fluct x) (t.pending x)) :
    ENNReal.ofReal (Real.exp (t.action.relicPartIn t.label a hG ((C.pi n t.label.ord_le).unionSites X.1) U (t.fluct x) (t.pending x) h).re) ≤ ∏ r ∈ t.relicsIn X.1, t.relicSup Sp f X r ((f.split x).2 X) := by
  classical
  rw [TermAction.relicPartIn, Complex.re_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  have hset : t.label.relics.attach.filter (fun r ↦ r.1.2 ⊆ (C.pi n t.label.ord_le).unionSites X.1) = t.relicsIn X.1 := Finset.ext fun r ↦ by simp [relicsIn]
  rw [hset]
  refine prod_le_prod fun r hr ↦ ?_
  have hrX : r.1.2 ⊆ (C.pi n t.label.ord_le).unionSites X.1 := (mem_filter.1 hr).2
  exact le_iSup₂_of_le x hx (le_iSup_of_le rfl (le_iSup₂_of_le _ (hU r.1 r.2 hrX) le_rfl))

end CoreTerm

/-- **The gauge fixings of the stages at real data** (Core, the proofs of `prop:lumped-real` and `lem:component-cost`): if the data of every stage have values in `G` and are within `ϱ_L/4` of `1` at the bonds inside the blocks of the gauge fixing, and the logarithms of the
normalisations are at most `z` in modulus, the real part of (K6) without the Jacobians is at most `N (100 L M R_n)⁴ z`, `N` the depth of the operation: the gauge actions are at least zero. -/
theorem Label.IsSmallOld.re_stageGaugeLog_le {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) {ε : ℕ → ℝ} (V : ComplexData N C.toScales) (hV : ∀ m : Fin P.depth, ∀ μ x, hX.pairLabelData hL 𝔫 Z V B.toForms m (P.oldOrder n + m) μ x ∈ G.carrier)
    (hb : ∀ m : Fin P.depth, ∀ z ∈ ℓ.stageGaugeSites P.toOperationParams X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2),
      ∀ b ∈ bondsIn (C.blockPts ((hX.isActive.oldOrder_add_lt m.2).trans_le ℓ.ord_le) (CubeGrid.parent (C.cells _ ((hX.isActive.oldOrder_add_lt m.2).trans_le ℓ.ord_le).le) (C.cells _ ((hX.isActive.oldOrder_add_lt m.2).trans_le ℓ.ord_le)) z)),
        ‖(hX.pairLabelData hL 𝔫 Z V B.toForms m (P.oldOrder n + m) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ blockTransportRadius C.L / 4)
    {z R : ℝ} (hz : ∀ m : Fin P.depth, |Real.log (gaugeNormalisation G (𝔫.g (P.oldOrder n + m)) (ε (P.oldOrder n + m)))| ≤ z) (hR : ∀ m : Fin P.depth, (C.R (P.oldOrder n + m) : ℝ) ≤ R) :
    (hX.stageGaugeLog hL 𝔫 Z B ε V).re ≤ P.depth * ((100 * (C.L * C.M * R)) ^ 4 * z) := by
  rw [Label.IsSmallOld.stageGaugeLog, ← sum_neg_distrib, Complex.re_sum]
  refine (sum_le_card_nsmul univ _ ((100 * (C.L * C.M * R)) ^ 4 * z) fun m _ ↦ ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hG₀ : 0 ≤ (hX.pairStageGaugeAction hL 𝔫 Z B V m).re := by
    rw [Label.IsSmallOld.pairStageGaugeAction, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) (Scales.re_complexGaugeFixing_nonneg (hV m) (hb m))
  have h0 := (abs_nonneg _).trans (hz m)
  have hcard : (((C.L ^ 4 - 1) * #(ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)) : ℕ) : ℝ) ≤ (100 * (C.L * C.M * R)) ^ 4 := by
    have h1 := Nat.mul_le_mul (Nat.sub_le (C.L ^ 4) 1) (hX.card_stageGaugePoints_le (Nat.le_add_right _ _) (hX.isActive.oldOrder_add_lt m.2))
    calc _ ≤ ((C.L ^ 4 * (100 * (C.M * C.R (P.oldOrder n + m))) ^ 4 : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (100 * (C.L * C.M * (C.R (P.oldOrder n + m) : ℝ))) ^ 4 := by push_cast; ring
      _ ≤ _ := by have := hR m; gcongr
  rw [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
  have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hz m)) (Nat.cast_nonneg (α := ℝ) ((C.L ^ 4 - 1) * #(ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2))))
  have h3 := mul_le_mul_of_nonneg_right hcard h0
  linarith only [hG₀, h2, h3]

/-- **The lumped term at a real pair, the sum of its parts** (Core, `prop:lumped-real`): let the arguments of the boundary terms which count in the body and of the relic terms of the regions in `X` lie in their domains, let `e₁` and `e₂` bound the regular terms and the
`𝐑`-terms of the old and of the new label in the body, let the Wilson part have a real part of at most `-𝔞 + e₃`, and let `e₄`, `e₅`, `e₆` bound the action outside the inner part, the gauge fixings, and the remainder of the denominator. Then
`e^{Re 𝖥_X} ≤ exp(𝖪_n(X) + 𝖡_n(X) + ∑ e_i) e^{-𝔞} ∏ e^Ĉ`, with the product over the relic regions in `X`. -/
theorem CoreTerm.exp_re_lumpedValue_le {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp) (hc : t.HasCountableBoundaryTerms) (hB₀ : 0 ≤ c.B₀) (hκ : kappaC + 1 ≤ c.κ)
    {P' : Type*} {T' : TermAction N C P'} {ℓ' : Label C n} {g : ℕ → ℝ} {op : ℕ → ROperationParams} {γr : ℝ} {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)} (h𝒳 : t.label.AreSmallOld (op n).toOperationParams 𝒳) (hL : 28 ≤ C.L)
    {R : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ 𝒳) (hXl : X ∈ t.label.largeComponents) {𝒵 : t.label.BodyCentre (op n).toOperationParams G (c.stageNumbers g).cubeTest.hG} {f : t.ComponentForm} {x : t.Field} (hx : x ∈ t.history)
    {U c₁ : GField G C.size} {φ : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G} {H₁ H₂ H₃ : Form1 N C.size} {W : ComplexData N C.toScales} {V : GField G (C.cellNum n)}
    (hbd : ∀ j : Fin n, ∀ Y ∈ t.label.boundaryDomains j, t.label.readingSet j.2 Y ((t.bFamily j).support Y) ⊆ t.label.bodyDomain X 0 →
      (PairOn.ofCurrent (C.spacing 0) c.hG _ c₁.toConfig, 1, fun i : Fin (j + 1) ↦ t.formation.boundaryFields c.boundaryParams c₁ (i + 1)) ∈ (t.bFamily j).domain Y (t.fluct x) (t.pending x))
    (hrel : ∀ r (hr : r ∈ t.label.relics), r.2 ⊆ (C.pi n t.label.ord_le).unionSites X →
      (PairOn.ofCurrent (C.spacing 0) c.hG _ c₁.toConfig, 1, fun i : Fin r.1 ↦ t.formation.boundaryFields c.boundaryParams c₁ (i + 1)) ∈ t.relicArguments Sp r hr (t.fluct x) (t.pending x))
    {𝔞 e₁ e₂ e₃ e₄ e₅ e₆ : ℝ}
    (h₁ : ‖t.action.regularPartIn D t.label (C.spacing 0) c.hG (t.label.bodyDomain X 0) c₁.toConfig + t.action.rPartIn t.label (C.spacing 0) c.hG (t.label.bodyDomain X 0) c₁.toConfig‖ ≤ e₁)
    (h₂ : ‖T'.regularPartIn D ℓ' (C.spacing 0) c.hG (t.label.bodyDomain X 0) U.toConfig + T'.rPartIn ℓ' (C.spacing 0) c.hG (t.label.bodyDomain X 0) U.toConfig‖ ≤ e₂)
    (h₃ : (h𝒳.wilsonPart hL (c.stageNumbers g) R s X t.action.cutoff 𝒵 U.toConfig φ H₁ H₂ H₃).re ≤ -𝔞 + e₃)
    (h₄ : ‖h𝒳.bodyOuterAction hL (c.stageNumbers g) R s X t.action.cutoff 𝒵 U.toConfig φ H₁ H₂ H₃‖ ≤ e₄)
    (h₅ : ((h𝒳 X hX).stageGaugeLog hL (c.stageNumbers g) (𝒵.label X) (𝒵.label X).coord (fun j ↦ (c.historyTests.ε j).toReal) W).re ≤ e₅)
    (h₆ : |t.label.boxRemainder (op n) X (c.stageNumbers g) (R X) s c.hG V| ≤ e₆) :
    ENNReal.ofReal (Real.exp (t.lumpedValue D c T' ℓ' g op γr h𝒳 hL R s hX 𝒵 U c₁ φ H₁ H₂ H₃ (t.fluct x) (t.pending x) W V).re) ≤
      ENNReal.ofReal (Real.exp (t.numbersCost c g op γr ((C.pi n t.label.ord_le).unionSites X) + t.boundaryCost c ((C.pi n t.label.ord_le).unionSites X) + (e₁ + e₂ + e₃ + e₄ + e₅ + e₆))) *
        ENNReal.ofReal (Real.exp (-𝔞)) * ∏ r ∈ t.relicsIn X, t.relicSup Sp f ⟨X, hXl⟩ r ((f.split x).2 ⟨X, hXl⟩) := by
  have hK := (le_abs_self _).trans (t.abs_attachedNumbers_le c g op γr (h𝒳 X hX))
  have hBd := two_mul_norm_boundaryPartIn_le ht hc hB₀ hκ (h𝒳 X hX) hbd
  have hBr := (Complex.re_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg (t.action.boundaryPartIn t.label (C.spacing 0) c.hG (t.label.bodyDomain X 0) c₁.toConfig (t.fluct x) (t.pending x) (t.formation.boundaryFields c.boundaryParams c₁))) one_le_two)
  have hr₁ := (Complex.re_le_norm _).trans h₁
  have hr₂ := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h₂)
  have hr₄ := (Complex.re_le_norm _).trans h₄
  have hr₆ := (le_abs_self _).trans h₆
  refine le_trans ?_ (mul_le_mul_right (exp_re_relicPartIn_le ⟨X, hXl⟩ hx hrel) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  simp only [CoreTerm.lumpedValue, CoreTerm.termsIn, Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hr₁ hr₂ ⊢
  linarith only [hK, hBd, hBr, hr₁, hr₂, h₃, hr₄, h₅, hr₆]

end CoreLean.WilsonLoop

end
