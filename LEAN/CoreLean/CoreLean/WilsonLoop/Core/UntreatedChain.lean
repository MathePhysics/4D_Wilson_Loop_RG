module

public import CoreLean.WilsonLoop.Core.ConstructionRun
public import CoreLean.WilsonLoop.Core.OldComponentOrders
public import CoreLean.WilsonLoop.Core.OperationBareDensity
public import CoreLean.WilsonLoop.Core.StepRelativeFactor
public import CoreLean.WilsonLoop.Core.StepZetaOld

/-!
# The steps between an old region and its component

Let `X` be a small and old component of a term of the order `n`, `Z = Z_h ∩ X`.  The term is formed from a term of the order `h` by steps and by operations none of which acts on the component
which contains `Z` (Core, `BALABAN_CORE.tex`, `lem:untreated-factor`).  Every field of the term lies over a field of the first one, and the density of `X` is at most that of `Z` at this field times
the gauge fixings and the Gaussian weights of the steps in `X`.

* `StepFrame.UntreatedChain`: a term is formed from another one by steps and by operations which treat no component in a given set, with the field of the first term under a field of the last one.
* `Label.chainFactor`, `Label.chainWeight`: the gauge fixing and the Gaussian weight of a step in `X`, and their product over the steps.
* `StepFrame.UntreatedChain.leastMass_le`: the least constant of the density of `X` with a weight.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-! ### The weights of the steps -/

namespace Label

variable {n : ℕ} (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (H : HistoryTests C G) (g : ℕ → ℝ) (γ : ℝ)

/-- **The gauge fixing and the Gaussian weight of the step `m + 1` in `X`**: the weight of the gauge fixing at the points of `T^{(m+1)}` in `W_m^{∼8} \ W_m^{∼5}`, at the field `V` of `T^{(m)}`, and
`exp(-(γ/(8N)) ∑ ‖A(b)‖²)`, over the bonds `b` of `T^{(m)}` in `X`, for the fluctuation field `A` of the scale `m + 1`. -/
def chainFactor (m : ℕ) (hm : m < n) (V : GField G (C.cellNum m)) (A : Form1 N C.size) : ℝ≥0∞ :=
  ENNReal.ofReal (H.𝔱.gaugeFixingWeight m (hm.trans_le ℓ.ord_le) (g m) (H.ε m).toReal (ℓ.stepGaugePoints X hm) V) *
    ENNReal.ofReal (Real.exp (-(γ / (8 * N)) * ∑ b ∈ C.bondsWithin m (hm.le.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X), ‖A b.1 ((C.cells m (hm.le.trans ℓ.ord_le)).centre b.2)‖ ^ 2))

/-- **The product of these weights over the steps** of the orders `h + 1, …, j`. -/
def chainWeight (h j : ℕ) (V : Data G C.toScales) (F : ScaleForms N C.size) : ℝ≥0∞ :=
  ∏ m : Fin n, if h ≤ m ∧ m < j then ℓ.chainFactor X H g γ m m.2 (V m) (F (m + 1)) else 1

variable {ℓ X H g γ}

omit [NeZero N] in
theorem chainWeight_self (h : ℕ) (V : Data G C.toScales) (F : ScaleForms N C.size) : ℓ.chainWeight X H g γ h h V F = 1 :=
  prod_eq_one fun m _ ↦ ite_eq_right (by omega)

omit [NeZero N] in
theorem chainWeight_succ {h j : ℕ} (hhj : h ≤ j) (hj : j < n) (V : Data G C.toScales) (F : ScaleForms N C.size) :
    ℓ.chainWeight X H g γ h (j + 1) V F = ℓ.chainWeight X H g γ h j V F * ℓ.chainFactor X H g γ j hj (V j) (F (j + 1)) := by
  have h1 : ℓ.chainFactor X H g γ j hj (V j) (F (j + 1)) = ∏ m : Fin n, if m = ⟨j, hj⟩ then ℓ.chainFactor X H g γ m m.2 (V m) (F (m + 1)) else 1 := by
    rw [prod_ite_eq' univ (⟨j, hj⟩ : Fin n), ite_eq_left (mem_univ _)]
  rw [h1, chainWeight, chainWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun m _ ↦ ?_
  rcases lt_trichotomy (m : ℕ) j with h2 | h2 | h2
  · have h3 : m ≠ ⟨j, hj⟩ := fun h ↦ h2.ne (congrArg Fin.val h)
    rw [ite_eq_right h3, mul_one]
    exact ite_congr (propext (and_congr_right fun _ ↦ by omega)) (fun _ ↦ rfl) fun _ ↦ rfl
  · have h3 : m = ⟨j, hj⟩ := Fin.ext h2
    rw [ite_eq_left h3, ite_eq_left (by omega), ite_eq_right (by omega), one_mul]
  · have h3 : m ≠ ⟨j, hj⟩ := fun h ↦ h2.ne' (congrArg Fin.val h)
    rw [ite_eq_right h3, mul_one, ite_eq_right (by omega), ite_eq_right (by omega)]

omit [NeZero N] in
theorem chainWeight_congr {h j : ℕ} {V V' : Data G C.toScales} {F F' : ScaleForms N C.size} (hV : ∀ m < j, V m = V' m) (hF : ∀ m < j, F (m + 1) = F' (m + 1)) :
    ℓ.chainWeight X H g γ h j V F = ℓ.chainWeight X H g γ h j V' F' := by
  refine prod_congr rfl fun m _ ↦ ?_
  split_ifs with h1
  · rw [hV m h1.2, hF m h1.2]
  · rfl

end Label

/-! ### The outer variable of a step in the component -/

namespace CoreTerm

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The fluctuation field of the step in a set** `S` whose sites in `Z_{n+1}` lie in the component `X` is at most the outer variable of `X`, in the square sums. -/
theorem sum_stepFluct_le (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} {S : Finset (Site C.size)}
    (hS : ∀ x ∈ S, x ∈ (stepLabel T Ω R Λ).Z (n + 1) → (stepLabel T Ω R Λ).compAt x = X) (y : t.stepTermField c f T Ω R Λ) :
    ∑ b ∈ C.bondsWithin n hk.le S, ‖t.stepFluct c f T Ω R Λ y (n + 1) b.1 ((C.cells n hk.le).centre b.2)‖ ^ 2 ≤ N * ∑ u : OuterIn T Ω R Λ X, ‖stepTermAout y u.1‖ ^ 2 := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = stepTermAout y := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 × Site (C.cellNum n) → ℝ, F = fun b ↦ ‖val (C.fluctOnBonds n hk _ A b)‖ ^ 2 := ⟨_, rfl⟩
  have h1 : ∀ b, ‖t.stepFluct c f T Ω R Λ y (n + 1) b.1 ((C.cells n hk.le).centre b.2)‖ ^ 2 = F b := fun b ↦ by
    rw [hF, stepFluct, Function.update_self, fluctForm_centre, ← hA]
  have hinj : Function.Injective fun u : OuterIn T Ω R Λ X ↦ C.bondOfUnitBond n hk _ u.1 := fun u u' h ↦ Subtype.ext (Scales.bondOfUnitBond_injective h)
  have hsub : (C.bondsWithin n hk.le S).filter (fun b ↦ F b ≠ 0) ⊆ univ.image fun u : OuterIn T Ω R Λ X ↦ C.bondOfUnitBond n hk _ u.1 := fun b hb ↦ by
    obtain ⟨hbS, hb0⟩ := mem_filter.1 hb
    have hbT : C.unitBond n hk b ∈ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ := by
      by_contra h
      exact hb0 (by rw [hF]; dsimp only; rw [Scales.fluctOnBonds_of_notMem _ h]; simp)
    have hbu : C.bondOfUnitBond n hk _ ⟨_, hbT⟩ = b := (C.unitBond n hk).symm_apply_apply b
    have hs : stepSite Ω R Λ (.inr (.inr ⟨_, hbT⟩)) ∈ S := by
      obtain ⟨h2, h3⟩ := Scales.mem_bondsWithin.1 hbS
      simp only [stepSite, hbu]
      split_ifs
      exacts [h3, h2]
    exact mem_image.2 ⟨⟨⟨_, hbT⟩, hS _ hs (stepSite_mem_Z T hΛ _)⟩, mem_univ _, hbu⟩
  calc _ = ∑ b ∈ (C.bondsWithin n hk.le S).filter (fun b ↦ F b ≠ 0), F b := (sum_congr rfl fun b _ ↦ h1 b).trans (sum_filter_ne_zero _).symm
    _ ≤ ∑ b ∈ univ.image fun u : OuterIn T Ω R Λ X ↦ C.bondOfUnitBond n hk _ u.1, F b := sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ by rw [hF]; positivity
    _ = ∑ u : OuterIn T Ω R Λ X, ‖val (A u.1)‖ ^ 2 := by
        rw [sum_image fun u _ u' _ h ↦ hinj h, hF]
        exact sum_congr rfl fun u _ ↦ congrArg (fun a : LieSpace _ ↦ ‖LieSpace.val a‖ ^ 2) (Scales.fluctOnBonds_bondOfUnitBond A u.1)
    _ ≤ ∑ u : OuterIn T Ω R Λ X, N * ‖A u.1‖ ^ 2 := sum_le_sum fun u _ ↦ by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_val_le (A u.1)) 2
        rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at h2
    _ = _ := by rw [← mul_sum, hA]

/-- **The component of an old component at a step** (Core, the proof of `lem:untreated-factor`): the component of `Z_{j+1}` in `X` contains exactly one component of `Z_j`, that in `X`, and its cubes are
those of the neighbourhood of the old region, at most `100⁴`. -/
theorem _root_.CoreLean.WilsonLoop.Label.IsSmallOld.exists_oldIn {j : ℕ} {t : CoreTerm C G j} {c : DensityConstants C G} {O : OldTestsConstants} {r : ℝ} {K : MinimiserConstants G r C.L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} {hk : j < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (j + 1) hk).Idx}
    {Λ : Finset (C.r (j + 1) hk).Idx} (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hhj : P.oldOrder n ≤ j) (hjn : j < n) (hext : ℓ.ExtendsIn (stepLabel T Ω R Λ) ((C.pi n ℓ.ord_le).unionSites X)) (Y : (stepLabel T Ω R Λ).largeComponents)
    (hY : (C.pi (j + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y.1 = ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) :
    ∃ Z : OldIn T Ω R Λ Y.1, (C.pi j t.label.ord_le).unionSites Z.1.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X ∧ (∀ Z', Z' = Z) ∧
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ (stepLabel T Ω R Λ).Z (j + 1) → (stepLabel T Ω R Λ).compAt x = Y.1) ∧
        Label.compCubes (.ofCascade Ω R Λ) T.hLR Y.1 = enlargeIter 10 (ℓ.oldCubes X hjn) ∧ #(Label.compCubes (.ofCascade Ω R Λ) T.hLR Y.1) ≤ 100 ^ 4 := by
  obtain ⟨Z, hZm, hZ⟩ := hX.exists_component hhj hjn hext.of_step
  have hYm : Y.1 ∈ (stepLabel T Ω R Λ).largeComponents := Y.2
  -- the component of the new label at a site of `X`
  have hcomp : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ (stepLabel T Ω R Λ).Z (j + 1) → (stepLabel T Ω R Λ).compAt x = Y.1 := fun x hx hxZ ↦
    Label.IsSmallOld.eq_component hext hYm hY (Label.compAt_mem_largeComponents hxZ) (Label.mem_unionSites_compAt hxZ) hx
  have hsite : ∀ Z' : t.label.largeComponents, stepSite Ω R Λ (.inl Z') ∈ (C.pi j t.label.ord_le).unionSites Z'.1 := fun Z' ↦ mem_unionSites.2 (by
    rw [stepSite, cubeOf_centre]
    exact (Label.nonempty_of_mem_largeComponents Z'.2).choose_spec)
  have hZin : stepComp T Ω R Λ (.inl ⟨Z, hZm⟩) = Y.1 := hcomp _ (mem_inter.1 (hZ ▸ hsite ⟨Z, hZm⟩)).2 (stepSite_mem_Z T hΛ _)
  refine ⟨⟨⟨Z, hZm⟩, hZin⟩, hZ, fun Z' ↦ ?_, hcomp, ?_, ?_⟩
  · have h1 : stepSite Ω R Λ (.inl Z'.1) ∈ (C.pi (j + 1) (stepLabel T Ω R Λ).ord_le).unionSites Y.1 := (Label.compAt_eq_iff hYm).1 Z'.2
    exact Subtype.ext (Subtype.ext (Label.IsSmallOld.eq_component hext.of_step hZm hZ Z'.1.2 (hsite Z'.1) (mem_inter.1 (hY ▸ h1)).2))
  · refine (C.r (j + 1) hk).unionSites_injective ((Label.unionSites_compCubes hYm).trans (hY.trans ?_))
    rw [hX.Z_inter j hhj hjn, Label.oldNbhd_of_lt hjn]
  · obtain ⟨h1, c₀, hc₀⟩ := hX.inCube_inter (j + 1) (hhj.trans (Nat.le_succ j)) hjn
    have h2 : Label.compCubes (.ofCascade Ω R Λ) T.hLR Y.1 ⊆ box c₀ fun _ ↦ 100 := (C.r (j + 1) hk).unionSites_subset_unionSites.1
      (((Label.unionSites_compCubes hYm).trans hY).subset.trans hc₀)
    exact (card_le_card h2).trans (by simpa using Cubes.card_box_le c₀ fun _ ↦ 100)

end CoreTerm

/-! ### The chain -/

namespace StepFrame

/-- **A term is formed from the term `t₀` by steps and by operations which treat no component in the set `S`** (Core, `lem:untreated-factor`), with the field of `t₀` under each of its fields. An operation
follows a step, so that no relic region of its term has its order. -/
inductive UntreatedChain (Φ : StepFrame C G) (hL : 28 ≤ C.L) (K : StepConsts G) (S : Finset (Site C.size)) {h : ℕ} (t₀ : FormedTerm C G h) :
    ∀ {j : ℕ} (t : FormedTerm C G j), (t.1.Field → t₀.1.Field) → Prop
  | refl : UntreatedChain Φ hL K S t₀ t₀ id
  | step {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field} (hk : j < C.k) {D : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p) (a : ℝ)
      (ht : t.1.IsDensityTerm Φ.c D Φ.Sp) (hc : UntreatedChain Φ hL K S t₀ t b) :
      UntreatedChain Φ hL K S t₀ (d.formed a) fun y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ ↦ b (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))
  | operation {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field} {Dc : DensityCouplings N C} {P : ROperationParams} {s : ℝ} (D : t.2.ROperationData P)
      {r : Finset (C.pi j t.1.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : t.1.label.RChoice} {w : t.2.RWeights P ρ} {F : t.2.RSpace P hL ρ → ℂ} (hF : Measurable F)
      {𝒜 : TermAction N C (ROperationData.RPending t.2 P ρ)} {Q : Set (t.2.RSpace P hL ρ)} (hQ : MeasurableSet Q) (ht : t.1.IsDensityTerm Φ.c Dc Φ.Sp) (hrel : t.1.label.relicsAt j = ∅)
      (hρ : ρ.TreatsSmallOld P.toOperationParams) (hS : Disjoint S ρ.region) (h8 : 8 ≤ P.width) (hw : D.IsOperationWeights hL r (Φ.c.stageNumbers Φ.s.g) s w) (hkept : D.IsKept hL 𝒜 Q)
      (hc : UntreatedChain Φ hL K S t₀ t b) :
      UntreatedChain Φ hL K S t₀ ⟨D.rNewTerm hL r Φ.c w F hF 𝒜 Q hQ, D.rNewForm hL r Φ.c w F hF 𝒜 Q hQ⟩ fun y : t.2.RSpace P hL ρ ↦ b (D.basePoint y)

namespace UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field}

theorem le (hc : Φ.UntreatedChain hL K S t₀ t b) : h ≤ j := by
  induction hc with
  | refl => exact le_rfl
  | step _ _ _ _ _ ih => exact ih.trans (Nat.le_succ _)
  | operation _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- **The least constant of the density of an old component with a weight** (Core, the proof of `lem:untreated-factor`, step (5)): at most that of the old region with the supremum of the weight over the
fields above a field, times the weights of the steps, and the numbers `κ_m` which bound the Gaussian integrals. -/
theorem leastMass_le (hc : Φ.UntreatedChain hL K S t₀ t b) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X)) {κ : ℕ → ℝ≥0∞}
    (hκ : ∀ m, h ≤ m → m < n → ∀ q : ℕ, q ≤ 8 * (100 ^ 4 * (C.L * (C.M * C.R (m + 1))) ^ 4) →
      ENNReal.ofReal (Real.sqrt (8 * Real.pi / WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) ^ (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) * q)) ≤ κ m)
    (Y : t.1.label.largeComponents) (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = ℓ.Z h ∩ (C.pi n ℓ.ord_le).unionSites X) {Q Q₀ : ROperationParams} (hQ : Q = Q₀ ∨ h < j)
    (q : t.1.Field → ℝ≥0∞) :
    leastMass t.2 Q Y (fun x ψ ↦ q (t.2.replace Y x ψ) * t.1.bareDensity Φ.c Φ.Sp t.2 Y x ψ) ≤
      (∏ m ∈ Ico h j, κ m) * leastMass t₀.2 Q₀ Y₀ fun x ψ ↦
        (⨆ y, ⨆ _ : b y = t₀.2.replace Y₀ x ψ, q y * ℓ.chainWeight X Φ.c.historyTests Φ.s.g (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) h j (t.1.data y) (t.1.fluct y)) *
          t₀.1.bareDensity Φ.c Φ.Sp t₀.2 Y₀ x ψ := by
  subst hSX
  induction hc generalizing Q with
  | refl =>
    obtain rfl : Q = Q₀ := hQ.resolve_right (lt_irrefl _)
    obtain rfl : Y = Y₀ := Subtype.ext ((C.pi h t₀.1.label.ord_le).unionSites_injective (hY.trans hY₀.symm))
    rw [Ico_self, prod_empty, one_mul]
    refine leastMass_mono _ Q Y fun x ψ ↦ mul_le_mul' (le_iSup₂_of_le (t₀.2.replace Y x ψ) rfl ?_) le_rfl
    rw [Label.chainWeight_self, mul_one]
  | @step j t b hk Dc p d a ht hc ih =>
    have := d.isWide
    have hhj := hc.le
    have hjn' : j < n := hjn
    have hext' : ℓ.ExtendsIn (stepLabel d.T p.region p.R p.newΛ) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hΛ := d.isRegionStep.newΛ_eq
    have hf := d.isRegionStep.stateLocal
    obtain ⟨⟨⟨Z, hZm⟩, hZin⟩, hZ, huniq, hcomp, hcubes, hcard⟩ := hX.exists_oldIn hΛ (hh.trans hhj) hjn' hext' Y hY
    have hγ : WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM = WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM :=
      congrArg (fun K : StepConsts G ↦ WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) d.consts_eq
    have hγ0 : 0 < WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM := WalkFamilies.gammaGap_pos _ _ _
    obtain ⟨φ, Rn, Bn, e, hφ, h𝒜⟩ := d.action_eq
    -- the weight of the old field
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : t.1.Field → ℝ≥0∞, p₀ = fun x ↦ ⨆ y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ, ⨆ _ : oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y) = x,
        q y * ℓ.chainFactor X Φ.c.historyTests Φ.s.g (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) j hjn' (t.1.stepTermData Φ.c t.2 d.T p.region p.R p.newΛ y j)
          (t.1.stepFluct Φ.c t.2 d.T p.region p.R p.newΛ y (j + 1)) := ⟨_, rfl⟩
    have hstep := leastMass_bareDensity_stepNewTerm_le (hΛ := hΛ) (A₀ := d.A₀) (hγr := d.γr_nonneg) (hSb := d.innerSet_subset) (m := d.m) (hM := d.M_le) (hf := hf) (t' := d.t')
      (hF := d.measurable_F) (hS := d.measurableSet_S) (𝒜 := d.𝒜) hL ht ((congrArg TermAction.relic h𝒜).trans rfl) d.history_old Y ⟨⟨Z, hZm⟩, hZin⟩ huniq hγ0 Q Q₀ (p₁ := q) (p := p₀) (κ := 1) one_ne_zero fun y _ ↦ ?_
    · refine hstep.trans ?_
      have hih := ih (Q := Q₀) hjn'.le hext'.of_step ⟨Z, hZm⟩ hZ (.inl rfl) p₀
      have hk' := hκ j hhj hjn' (Fintype.card (OuterIn d.T p.region p.R p.newΛ Y.1)) ((card_outerIn_le hΛ Y).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)))
      rw [one_mul, hγ, prod_Ico_succ_top hhj, mul_comm (∏ m ∈ Ico h j, κ m), mul_assoc]
      refine mul_le_mul' hk' (hih.trans (mul_le_mul' le_rfl (leastMass_mono _ Q₀ Y₀ fun x ψ ↦ mul_le_mul' ?_ le_rfl)))
      refine iSup₂_le fun x' hx' ↦ ?_
      rw [hp₀]
      dsimp only
      rw [ENNReal.iSup_mul]
      refine iSup_le fun y ↦ ?_
      rw [ENNReal.iSup_mul]
      refine iSup_le fun hy ↦ le_iSup₂_of_le y (hy ▸ hx') (le_of_eq ?_)
      have hfib : (t.2.split x').2 = (t.2.split (t.1.stepTermBase Φ.c t.2 d.T p.region p.R p.newΛ y)).2 := by
        rw [← hy, oldPoint, stepTermBase, split_fibrePoint, split_fibrePoint]
      have h1 : ℓ.chainWeight X Φ.c.historyTests Φ.s.g (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) h j (t.1.data x') (t.1.fluct x') =
          ℓ.chainWeight X Φ.c.historyTests Φ.s.g (WalkFamilies.gammaGap K.hG K.R₀ K.𝔫.rM) h j (t.1.stepTermData Φ.c t.2 d.T p.region p.R p.newΛ y) (t.1.stepFluct Φ.c t.2 d.T p.region p.R p.newΛ y) := by
        refine Label.chainWeight_congr (fun m hm ↦ ?_) fun m hm ↦ ?_
        · rw [stepTermData_of_lt y hm, hf.data_eq _ _ hfib, Function.update_of_ne hm.ne]
          rfl
        · rw [stepFluct, Function.update_of_ne (by omega), hf.fluct_eq _ _ hfib]
      rw [h1, mul_assoc, mul_comm (ℓ.chainFactor _ _ _ _ _ _ _ _), ← Label.chainWeight_succ hhj hjn']
      rfl
    · -- the weights of the step
      rw [one_mul, hp₀]
      refine le_iSup₂_of_le y rfl (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))))
      · refine (hX.zetaVal_le hext' (hh.trans hhj) hcubes _ _ _ _).trans (le_of_eq ?_)
        rw [d.isRegionStep.g_eq, stepTermData_self]
        rfl
      · have h1 := sum_stepFluct_le (f := t.2) (T := d.T) (Ω := p.region) (R := p.R) hΛ hcomp y
        have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
        have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hγ0 (mul_pos (by norm_num : (0 : ℝ) < 8) hN)).le
        rw [← hγ, neg_mul, neg_mul, neg_le_neg_iff]
        refine h2.trans (le_of_eq ?_)
        field_simp
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hext' : ℓ.ExtendsIn (t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    have hYs : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := hY
    have hYt : Y.1 ∉ ρ.treated := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents hYm
      have h2 : (C.pi j t.1.label.ord_le).centre c ∈ (C.pi j t.1.label.ord_le).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      exact disjoint_left.1 hS (mem_inter.1 (hYs ▸ h2)).2 (ρ.unionSites_subset_region h1 h2)
    have hfree : t.1.label.componentBonds Y.1 ∩ t.1.label.toDomainSeq.layerBonds j t.1.label.ord_le = ∅ := eq_empty_of_forall_notMem fun e he ↦ by
      obtain ⟨h1, h2⟩ := mem_inter.1 he
      refine (Label.mem_componentBonds.1 h1).2 ?_
      rw [Label.haarBonds_eq_innerBonds _ hrel]
      exact Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 h2).1
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : t.1.Field → ℝ≥0∞, p₀ = fun x ↦ ⨆ y : t.2.RSpace P' hL ρ, ⨆ _ : D.basePoint y = x, q y := ⟨_, rfl⟩
    refine (D.leastMass_bareDensity_rNewTerm_le ht hkept hρ h8 hw Y hYm hYt hfree Q Q₀ (p₁ := q) (p := p₀) fun y ↦ ?_).trans ?_
    · rw [hp₀]
      exact le_iSup₂_of_le y rfl le_rfl
    refine (ih (Q := Q₀) hjn (hext'.of_rLabel hS) ⟨Y.1, hYm⟩ hYs (.inl rfl) p₀).trans (mul_le_mul' le_rfl (leastMass_mono _ Q₀ Y₀ fun x ψ ↦ mul_le_mul' ?_ le_rfl))
    refine iSup₂_le fun x' hx' ↦ ?_
    rw [hp₀]
    dsimp only
    rw [ENNReal.iSup_mul]
    refine iSup_le fun y ↦ ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hy ↦ le_iSup₂_of_le y (hy ▸ hx') (mul_le_mul' le_rfl (le_of_eq ?_))
    refine Label.chainWeight_congr (fun m hm ↦ ?_) fun m hm ↦ ?_
    · rw [← hy]
      exact ((congrFun (D.data_rNewTerm hL r Φ.c w F hF 𝒜 S' hS' y) m).trans (Label.RChoice.newData_of_ne hm.ne)).symm
    · rw [← hy]
      exact (congrFun (D.fluct_rNewTerm hL r Φ.c w F hF 𝒜 S' hS' y) (m + 1)).symm

end UntreatedChain

end StepFrame

end CoreLean.WilsonLoop

end
