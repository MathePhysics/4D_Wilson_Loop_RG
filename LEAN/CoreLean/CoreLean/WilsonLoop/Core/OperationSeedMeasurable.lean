module

public import CoreLean.WilsonLoop.Core.OperationSeedIntegral
public import CoreLean.WilsonLoop.Core.OperationSeedTerms

/-!
# Borel functions in the exponentiation of an operation

Core (`BALABAN_CORE.tex`), `prop:r-local-terms`(ii), `cor:assigned-terms`(ii),
`lem:operation-seeds`(iii)–(v). The Borel assertions concern the functions on
their domains. Evaluating them requires a point in the domain at each field.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ}

/-- **Joint measurability on the real arguments and along families**
(Core, `prop:r-local-terms`(ii)). Real arguments are measured in the ambient
coordinates of the pair, rotation and boundary field. The fields may vary with
the parameters. -/
structure BoundaryFamily.IsSeedBorel {P : Type} [MeasurableSpace P] {hn : n ≤ C.k}
    (B : BoundaryFamily N (C.pi n hn) n P) (G : GaugeGroup N)
    (Y : Finset (C.pi n hn).Idx) : Prop where
  real : ∀ {W : Type} [MeasurableSpace W] (F : W → ScaleForms N C.size) (p : W → P)
    (q : W → BdArgs N C.size n (B.support Y)), Measurable F → Measurable p →
    Measurable (B.tripleEmbedding Y ∘ q) →
    (∀ w, q w ∈ B.domain Y (F w) (p w)) →
    (∀ w, BoundaryFamily.IsRealArg G (q w).1 (F w) (q w).2.1 (q w).2.2) →
    Measurable fun w ↦ B Y (q w).1 (F w) (p w) (q w).2.1 (q w).2.2
  family : ∀ {W : Type} [MeasurableSpace W] (F : W → ScaleForms N C.size) (p : W → P)
    (φ : PolydiscFamily (BdArgs N C.size n (B.support Y))) (z : W → (Fin φ.dim → ℂ)),
    Measurable F → Measurable p → Measurable z → φ.IsHolomorphic (B.tripleEmbedding Y) →
    (∀ w, z w ∈ φ.domain) → (∀ w, Set.MapsTo φ.toFun φ.domain (B.domain Y (F w) (p w))) →
    Measurable fun w ↦ B Y (φ.toFun (z w)).1 (F w) (p w)
      (φ.toFun (z w)).2.1 (φ.toFun (z w)).2.2

namespace StepFrame

variable {t : FormedTerm C G n} {ρ : t.1.label.RChoice}
  {P : ROperationParams} {Φ : StepFrame C G} {hL : 28 ≤ C.L} {op : ℕ → ROperationParams}
  {ν : LumpedNumbers} {r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)}
  {W : Type} [MeasurableSpace W]

/-- The two joint Borel clauses of `prop:r-local-terms`(ii) for the lumped terms
and their inheritance by the assigned shares in `cor:assigned-terms`(ii). -/
structure OperationTerms.IsSeedBorel (T : OperationTerms t P ρ) : Prop where
  lumped : ∀ X, (T.lumped X).term.IsSeedBorel G {(T.lumped X).cube}
  rest : ∀ Y ∈ restDomains ρ, T.rest.IsSeedBorel G Y

omit [NeZero N] in
theorem measurable_operationPending (P : ROperationParams) (ρ : t.1.label.RChoice)
    {x : W → t.1.Field} {V : W → GField G (C.cellNum n)} (hx : Measurable x) (hV : Measurable V) :
    Measurable fun w ↦ operationPending t P ρ (x w) (V w) :=
  by
    refine (t.1.measurable_pending.comp hx).prodMk (measurable_pi_iff.2 fun X ↦ ?_)
    refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun b ↦ ?_)
    · exact (measurable_pi_apply (⟨X.1, ρ.treated_subset X.2⟩ : t.1.label.largeComponents)).comp
        (measurable_snd.comp (t.2.split.measurable.comp hx))
    · exact (measurable_pi_apply b.1.2).comp ((measurable_pi_apply b.1.1).comp hV)

omit [NeZero N] in
theorem measurable_replaceField (P : ROperationParams) (ρ : t.1.label.RChoice)
    (X : t.1.label.largeComponents) (x : t.1.Field) (V : GField G (C.cellNum n)) :
    Measurable (replaceField (t := t) (ρ := ρ) P X x V) := by
  have hx : Measurable fun ψ : t.2.RField P ρ X.1 ↦ t.2.replace X x ψ.1 :=
    (t.2.measurable_replace X x).comp measurable_fst
  refine hx.prodMk (measurable_pi_iff.2 fun μ ↦ measurable_pi_iff.2 fun z ↦ ?_)
  by_cases h : (μ, z) ∈ ρ.fieldBonds P X.1
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_snd
  simp only [dite_eq_right h]
  split
  · exact (measurable_pi_apply z).comp ((measurable_pi_apply μ).comp (t.1.measurable_toBlock.comp hx))
  · exact measurable_const

omit [NeZero N] in
theorem _root_.CoreLean.WilsonLoop.Label.measurable_boxDensityCutoff
    {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
    {R : SignedPerm (Fin 4)} {s : ℝ} (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxDensityCutoff P X 𝔫 R s) :=
  ((measurable_boxWeightCutoff H.measurable_boxBackground).indicator
    (measurableSet_isBoxWeightDefined H)).comp (measurable_boxGauge.smul measurable_id)

/-- The tests selecting the fields used by `eq:component-operation` are Borel. -/
theorem measurableSet_isOperationPoint
    (hbox : ∀ X ∈ ρ.treated, t.1.label.IsBoxWeightMeasurable (op n) X
      (Φ.c.stageNumbers Φ.s.g) (r X) ν.smallness)
    (x : W → t.1.Field) (V : W → GField G (C.cellNum n))
    (hx : Measurable x) (hV : Measurable V) :
    MeasurableSet {w | Φ.IsOperationPoint hL op ν t r ρ (x w) (V w)} := by
  have hiff (w : W) : Φ.IsOperationPoint hL op ν t r ρ (x w) (V w) ↔
      x w ∈ t.1.history ∧ t.1.testFunction Φ.c (x w) ≠ 0 ∧
      (∀ X ∈ ρ.treated, t.1.operationTestFactor (op n) hL
        (Φ.c.stageNumbers Φ.s.g) X (r X) ν.smallness (x w) ≠ 0) ∧
      (∀ X ∈ ρ.treated, t.1.label.boxDensityCutoff (op n) X
        (Φ.c.stageNumbers Φ.s.g) (r X) ν.smallness (V w) ≠ 0) ∧
      (∀ b : Fin 4 × Site (C.cellNum n), (∀ X ∈ ρ.treated,
        b ∉ t.1.label.treatedBoxBonds (op n) X) → V w b.1 b.2 = t.1.toBlock (x w) b.1 b.2) ∧
      (∀ X ∈ ρ.treated, ∀ b ∈ t.1.label.boxGaugeTreeAt (op n) X (r X), V w b.1 b.2 = 1) ∧
      (∀ X ∈ ρ.first, t.1.label.componentTest X Φ.c.historyTests (V w) ≠ 0) ∧
      ∀ X ∈ ρ.treated, Φ.c.historyTests.regionTest n t.1.label.ord_le
        ((C.pi n t.1.label.ord_le).unionSites X \ t.1.label.oldNbhd X (n - 1) 4) (t.1.toBlock (x w)) ≠ 0 := by
    constructor <;> rintro ⟨a, b, c, d, e, f, g, h⟩ <;> exact ⟨a, b, c, d, e, f, g, h⟩
  simp only [hiff]
  refine measurableSet_setOfPred.2 (.and (measurableSet_setOfPred.1 (hx t.1.measurableSet_history))
    (.and (.not (.eq ((t.1.measurable_testFunction Φ.c).comp hx) measurable_const))
    (.and (.forall fun X ↦ .imp measurable_const (.not (.eq
      ((t.1.measurable_operationTestFactor _ _ _).comp hx) measurable_const)))
    (.and (.forall fun X ↦ .forall fun h ↦ .not (.eq
      ((measurable_boxDensityCutoff (hbox X h)).comp hV) measurable_const))
    (.and (.forall fun b ↦ .imp measurable_const (.eq ?_ ?_))
    (.and (.forall fun X ↦ .imp measurable_const (.forall fun b ↦ .imp measurable_const
      (.eq ?_ measurable_const))) (.and (.forall fun X ↦ .imp measurable_const
      (.not (.eq ((t.1.label.measurable_componentTest X Φ.c.historyTests).comp hV)
        measurable_const))) (.forall fun X ↦ .imp measurable_const
      (.not (.eq ((Φ.c.historyTests.measurable_regionTest n t.1.label.ord_le _).comp
        (t.1.measurable_toBlock.comp hx)) measurable_const))))))))))
  · exact (measurable_pi_apply b.2).comp ((measurable_pi_apply b.1).comp hV)
  · exact (measurable_pi_apply b.2).comp ((measurable_pi_apply b.1).comp (t.1.measurable_toBlock.comp hx))
  · exact (measurable_pi_apply b.2).comp ((measurable_pi_apply b.1).comp hV)

end StepFrame

namespace BoundaryFamily

variable {P : Type} [MeasurableSpace P] {hn : n ≤ C.k} {B : BoundaryFamily N (C.pi n hn) n P}
  {Y : Finset (C.pi n hn).Idx} {W : Type} [MeasurableSpace W]

/-- Evaluation at real points or along one family throughout a measurable
space of fields, as in `lem:operation-seeds`. -/
def IsSeedRead (B : BoundaryFamily N (C.pi n hn) n P) (G : GaugeGroup N)
    (Y : Finset (C.pi n hn).Idx) (F : W → ScaleForms N C.size) (p : W → P)
    (q : W → BdArgs N C.size n (B.support Y)) : Prop :=
  (Measurable (B.tripleEmbedding Y ∘ q) ∧ (∀ w, q w ∈ B.domain Y (F w) (p w)) ∧
    ∀ w, IsRealArg G (q w).1 (F w) (q w).2.1 (q w).2.2) ∨
  ∃ (φ : PolydiscFamily (BdArgs N C.size n (B.support Y))) (z : W → (Fin φ.dim → ℂ)),
    Measurable z ∧ φ.IsHolomorphic (B.tripleEmbedding Y) ∧ (∀ w, z w ∈ φ.domain) ∧
    (∀ w, Set.MapsTo φ.toFun φ.domain (B.domain Y (F w) (p w))) ∧ q = φ.toFun ∘ z

omit [NeZero N] [CompactSpace G.carrier] [MeasurableSpace P] in
theorem IsSeedRead.mem {F : W → ScaleForms N C.size} {p : W → P}
    {q : W → BdArgs N C.size n (B.support Y)} (h : B.IsSeedRead G Y F p q) (w : W) :
    q w ∈ B.domain Y (F w) (p w) := by
  rcases h with h | ⟨φ, z, -, -, hz, hφ, rfl⟩
  · exact h.2.1 w
  · exact hφ w (hz w)

omit [NeZero N] [CompactSpace G.carrier] in
theorem IsSeedBorel.measurable_read (h : B.IsSeedBorel G Y)
    {F : W → ScaleForms N C.size} {p : W → P}
    {q : W → BdArgs N C.size n (B.support Y)} (hF : Measurable F) (hp : Measurable p)
    (hr : B.IsSeedRead G Y F p q) :
    Measurable fun w ↦ B Y (q w).1 (F w) (p w) (q w).2.1 (q w).2.2 := by
  rcases hr with ⟨hq, hd, hr⟩ | ⟨φ, z, hz, hh, hd, hm, rfl⟩
  · exact h.real F p q hF hp hq hd hr
  · exact h.family F p φ z hF hp hz hh hd hm

end BoundaryFamily

namespace StepFrame

variable {t : FormedTerm C G n} {ρ : t.1.label.RChoice}
  {P : ROperationParams} {Φ : StepFrame C G} {hL : 28 ≤ C.L} {op : ℕ → ROperationParams}
  {ν : LumpedNumbers} {r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)}
  {W : Type} [MeasurableSpace W]

namespace OperationTerms

omit [NeZero N] in
/-- Measurability of an assigned share, including its zero value off the list
of domains in `cor:assigned-terms`. -/
theorem IsSeedBorel.measurable_seedRest {T : OperationTerms t P ρ} (h : T.IsSeedBorel)
    (Y : Finset (C.pi n t.1.label.ord_le).Idx)
    {F : W → ScaleForms N C.size} {p : W → OperationPending t P ρ}
    (hF : Measurable F) (hp : Measurable p) (q : BdArgs N C.size n univ)
    (hr : Y ∈ restDomains ρ → T.rest.IsSeedRead G Y F p
      (fun _ ↦ (q.1.restrict (subset_univ _), q.2))) :
    Measurable fun w ↦ T.seedRest Y (F w) (p w) q := by
  by_cases hy : Y ∈ restDomains ρ
  · have hm := (h.rest Y hy).measurable_read hF hp (hr hy)
    convert hm using 1
    funext w
    exact ite_eq_left ⟨hy, (hr hy).mem w⟩
  · simp only [seedRest, hy, false_and, ↓reduceIte]
    exact measurable_const

/-- Measurability of the weight on the retained fields in `lem:operation-seeds`(iii).
The conditions on the arguments are those of `eq:component-operation`. -/
theorem IsSeedBorel.measurable_seedWeight {T : OperationTerms t (op n) ρ} (h : T.IsSeedBorel)
    (X : ρ.treated) (x : t.1.Field) (V : GField G (C.cellNum n))
    (hbox : t.1.label.IsBoxWeightMeasurable (op n) X.1 (Φ.c.stageNumbers Φ.s.g)
      (r X) ν.smallness)
    {ψ : W → t.2.RField (op n) ρ X.1} (hψ : Measurable ψ) (q : W → T.SeedPoint X) :
    let y := replaceField (t := t) (ρ := ρ) (op n) ⟨X.1, ρ.treated_subset X.2⟩ x V ∘ ψ
    let F := fun w ↦ t.1.fluct (y w).1
    let p := fun w ↦ operationPending t (op n) ρ (y w).1 (y w).2
    (∀ w, Φ.IsOperationPoint hL op ν t r ρ (y w).1 (y w).2) →
    (∀ w, q w ∈ T.lumpedArguments Φ hL op X (F w) (p w)) →
    (T.lumped X).term.IsSeedRead G {(T.lumped X).cube} F p q →
    Measurable fun w ↦ T.seedWeight Φ hL op ν r X x V (ψ w) (q w) := by
  intro y F p hy hq hr
  have hm : Measurable y := (measurable_replaceField (t := t) _ ρ _ x V).comp hψ
  have hF : Measurable F := t.1.measurable_fluct.comp hm.fst
  have hp : Measurable p := measurable_operationPending (t := t) _ ρ hm.fst hm.snd
  have htest : Measurable fun w ↦ t.1.operationTestFactor (op n) hL
      (Φ.c.stageNumbers Φ.s.g) X.1 (r X) ν.smallness (y w).1 :=
    (t.1.measurable_operationTestFactor _ _ _).comp hm.fst
  have hcut := (measurable_boxDensityCutoff hbox).comp hm.snd
  have hv := (h.lumped X).measurable_read hF hp hr
  convert (Complex.measurable_ofReal.comp (hcut.mul htest)).mul
    (Complex.measurable_exp.comp hv) using 1
  funext w
  exact ite_eq_left ⟨hy w, hq w⟩

/-- The extension by zero used in the integral is Borel if the selected
arguments are admitted throughout the operation points. -/
theorem IsSeedBorel.measurable_seedWeight_zero {T : OperationTerms t (op n) ρ}
    (h : T.IsSeedBorel) (X : ρ.treated) (x : t.1.Field) (V : GField G (C.cellNum n))
    (hbox : ∀ Y ∈ ρ.treated, t.1.label.IsBoxWeightMeasurable (op n) Y
      (Φ.c.stageNumbers Φ.s.g) (r Y) ν.smallness)
    (q : t.2.RField (op n) ρ X.1 → T.SeedPoint X) :
    let y := replaceField (t := t) (ρ := ρ) (op n) ⟨X.1, ρ.treated_subset X.2⟩ x V
    let S := {ψ | Φ.IsOperationPoint hL op ν t r ρ (y ψ).1 (y ψ).2}
    let F := fun ψ : S ↦ t.1.fluct (y ψ).1
    let p := fun ψ : S ↦ operationPending t (op n) ρ (y ψ).1 (y ψ).2
    (∀ ψ : S, q ψ ∈ T.lumpedArguments Φ hL op X (F ψ) (p ψ)) →
    (T.lumped X).term.IsSeedRead G {(T.lumped X).cube} F p (fun ψ : S ↦ q ψ) →
    Measurable fun ψ ↦ T.seedWeight Φ hL op ν r X x V ψ (q ψ) := by
  intro y S F p hq hr
  have hy : Measurable y := measurable_replaceField (t := t) _ ρ _ x V
  have hs : MeasurableSet S := measurableSet_isOperationPoint (hL := hL)
    (t := t) (ρ := ρ) hbox _ _ hy.fst hy.snd
  refine measurable_of_restrict_of_restrict_compl hs
    (h.measurable_seedWeight X x V (hbox _ X.2) measurable_subtype_coe
      (fun ψ : S ↦ q ψ) (fun ψ ↦ ψ.2) hq hr) ?_
  convert (measurable_const : Measurable (fun _ : ↥(Sᶜ : Set _) ↦ (0 : ℂ))) using 1
  funext ψ
  exact ite_eq_right (fun hh ↦ ψ.2 hh.1)

omit [NeZero N] in
/-- Measurability of the difference of the assigned terms
in `lem:operation-seeds`(v), including the variation of the fluctuation fields. -/
theorem IsSeedBorel.measurable_seedDifference {T : OperationTerms t P ρ}
    {u : FormedTerm C G n} {ρ' : u.1.label.RChoice} {T' : OperationTerms u P ρ'}
    (h : T.IsSeedBorel) (h' : T'.IsSeedBorel) (Y : Finset (C.pi n t.1.label.ord_le).Idx)
    {x : W → t.1.Field} {V : W → GField G (C.cellNum n)} {F : W → ScaleForms N C.size}
    (hx : Measurable x) (hV : Measurable V) (hF : Measurable F)
    (x' : u.1.Field) (V' : GField G (C.cellNum n)) (q : BdArgs N C.size n univ)
    (hr : Y ∈ restDomains ρ → T.rest.IsSeedRead G Y F
      (fun w ↦ operationPending t P ρ (x w) (V w)) (fun _ ↦ (q.1.restrict (subset_univ _), q.2)))
    (hr' : Y ∈ restDomains ρ' → T'.rest.IsSeedRead G Y F
      (fun _ ↦ operationPending u P ρ' x' V') (fun _ ↦ (q.1.restrict (subset_univ _), q.2))) :
    Measurable (T.seedDifference T' x V x' V' F q Y) :=
  (h.measurable_seedRest Y hF (measurable_operationPending (t := t) P ρ hx hV) q hr).sub
    (h'.measurable_seedRest Y hF measurable_const q hr')

end OperationTerms

/-- Joining the orientation parts of a seed measure preserves Borel measurability
(Core, `lem:operation-seeds`(iii)). -/
theorem measurable_seedWeight_sigma {Ω : SignedPerm (Fin 4) → Type}
    [m : ∀ R, MeasurableSpace (Ω R)] {w : (Σ R, Ω R) → ℂ}
    (hw : ∀ R, Measurable fun ψ ↦ w ⟨R, ψ⟩) : Measurable w :=
  fun _ hU ↦ (MeasurableSpace.measurableSet_iInf
    (m := fun R ↦ (m R).map (Sigma.mk R))).2 fun R ↦ hw R hU

/-- The finite product defining `w_F` in `lem:operation-seeds`(iv) is Borel. -/
theorem measurable_seedFamilyWeight {S : Type*} {Ω : S → Type*} [∀ σ, MeasurableSpace (Ω σ)]
    {w : ∀ σ, Ω σ → ℂ} (hw : ∀ σ, Measurable (w σ)) (F : Finset S) :
    Measurable (seedFamilyWeight w F) :=
  Finset.measurable_prod _ fun σ _ ↦ (hw σ).comp (measurable_pi_apply σ)

end StepFrame

end CoreLean.WilsonLoop

end
