import CoreLean.ParamTriple
import CoreLean.AverageHoloLogRel

/-!
# The block norms of data, fields and sources in divergence form are seminorm kinds

`lem:walk-expansion-parameters` (as formalised, `WalkExpansionParametersStatement`) takes the properties
`ObjKind.IsSeminormKind` of the kinds of its families: each `[·]_y` is subadditive, continuous in the object and along
the moves `e^{ia₀A'}U` of the configuration (F591), dominates the norm with a constant independent of the
configuration, the restrictions are compatible, and the action of a gauge transformation is a continuous linear map.
For the kinds of `prop:parameter-field` (`dataKind`, `fieldKind1 β`, `divKind β`) the block norms are sums of
suprema over finite sets (the sites of a block, of a window, the bonds of a layer, the pairs of a window with the
shortest paths between them, which have bounded lengths), of functions which are continuous in the object and in the
configuration; a supremum over a finite set of continuous functions is continuous (`continuous_sSup_finite`) and
subadditive when its functions are (`sSup_finite_add_le`).
* the generic lemmata; `dataKind_isSeminormKind`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal

/-! ### Suprema over finite sets -/

/-- A supremum over a finite set of continuous functions is continuous. -/
lemma continuous_sSup_finset {α X : Type*} [TopologicalSpace X] (s : Finset α) (g : α → X → ℝ)
    (hg : ∀ a, Continuous (g a)) : Continuous fun f => sSup ((fun a => g a f) '' (s : Set α)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have e : ∀ f, sSup ((fun a => g a f) '' ((insert a s : Finset α) : Set α)) =
          max (g a f) (sSup ((fun a => g a f) '' (s : Set α))) := fun f => by
        rw [Finset.coe_insert, Set.image_insert_eq,
          csSup_insert ((s.finite_toSet.image _).bddAbove) ((Finset.coe_nonempty.2 hs).image _)]
      simp_rw [e]
      exact (hg a).max ih
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hg a

/-- A supremum `sup{g_a(f) | P a}` over a finite set of continuous functions is continuous in `f`. -/
lemma continuous_sSup_finite {α X : Type*} [TopologicalSpace X] {P : α → Prop} (hP : {a | P a}.Finite)
    (g : α → X → ℝ) (hg : ∀ a, Continuous (g a)) : Continuous fun f => sSup {t | ∃ a, P a ∧ t = g a f} := by
  have e : ∀ f, {t | ∃ a, P a ∧ t = g a f} = (fun a => g a f) '' (hP.toFinset : Set α) := fun f => by
    ext t
    simp [eq_comm]
  simp_rw [e]
  exact continuous_sSup_finset _ g hg

/-- A supremum over a finite set of nonnegative subadditive functions is subadditive. -/
lemma sSup_finite_add_le {α X : Type*} [Add X] {P : α → Prop} (hP : {a | P a}.Finite) (g : α → X → ℝ)
    (h0 : ∀ a f, 0 ≤ g a f) (hle : ∀ a f f', g a (f + f') ≤ g a f + g a f') (f f' : X) :
    sSup {t | ∃ a, P a ∧ t = g a (f + f')} ≤ sSup {t | ∃ a, P a ∧ t = g a f} + sSup {t | ∃ a, P a ∧ t = g a f'} := by
  have hb : ∀ h : X, BddAbove {t | ∃ a, P a ∧ t = g a h} := fun h =>
    (hP.image fun a => g a h).subset (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩) |>.bddAbove
  have hn : ∀ h : X, 0 ≤ sSup {t | ∃ a, P a ∧ t = g a h} := fun h =>
    Real.sSup_nonneg (by rintro _ ⟨a, -, rfl⟩; exact h0 a h)
  by_cases hne : ∃ a, P a
  · obtain ⟨a₀, ha₀⟩ := hne
    refine csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (hle a f f').trans (add_le_add (le_csSup (hb f) ⟨a, ha, rfl⟩) (le_csSup (hb f') ⟨a, ha, rfl⟩))
  · push Not at hne
    have e : {t | ∃ a, P a ∧ t = g a (f + f')} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun a ha => absurd ha (hne a)
    rw [e, Real.sSup_empty]
    exact add_nonneg (hn f) (hn f')

/-- An element of a finite set is at most its supremum. -/
lemma le_sSup_finite {α : Type*} {P : α → Prop} (hP : {a | P a}.Finite) (g : α → ℝ) {a : α} (ha : P a) :
    g a ≤ sSup {t | ∃ a, P a ∧ t = g a} :=
  le_csSup ((hP.image g).subset (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩) |>.bddAbove) ⟨a, ha, rfl⟩

/-! ### Data -/

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The block norm of data is a seminorm kind.** -/
theorem dataKind_isSeminormKind : (dataKind (N := N) S).IsSeminormKind where
  add_le U f g y := by
    have := sSup_finite_add_le (P := fun c : LBond S => layerInitialCenter c = y) (Set.toFinite _)
      (fun c (h : LBond S → Mat) => ‖h c‖) (fun _ _ => norm_nonneg _) (fun c h h' => norm_add_le _ _) f g
    exact this
  cont U y := continuous_sSup_finite (P := fun c : LBond S => layerInitialCenter c = y) (Set.toFinite _)
    (fun c (h : LBond S → Mat) => ‖h c‖) (fun c => (continuous_apply c).norm)
  cont_move U f y := continuous_const
  dom := ⟨1, fun U f => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun y _ =>
      Real.sSup_nonneg (by rintro _ ⟨c, -, rfl⟩; exact norm_nonneg _))).2 fun c => ?_
    calc ‖f c‖ ≤ (dataKind (N := N) S).blk U f (layerInitialCenter c) :=
          le_sSup_finite (P := fun c' : LBond S => layerInitialCenter c' = layerInitialCenter c) (Set.toFinite _)
            (fun c' => ‖f c'‖) rfl
      _ ≤ ∑ y, (dataKind (N := N) S).blk U f y :=
          Finset.single_le_sum (f := fun y => (dataKind (N := N) S).blk U f y)
            (fun y _ => Real.sSup_nonneg (by rintro _ ⟨c, -, rfl⟩; exact norm_nonneg _)) (Finset.mem_univ _)⟩
  rest_rest X Y f hXY := by
    funext c
    classical
    simp only [dataKind]
    by_cases h1 : BlockFormDirichlet.LayerBump.initialFine S c ∈ X
    · simp [h1, hXY h1]
    · simp [h1]
  act_clm u := ⟨LinearMap.toContinuousLinearMap
    { toFun := (dataKind (N := N) S).act u
      map_add' := fun f g => funext fun c => Ad_add _ _ _
      map_smul' := fun a f => funext fun c => Ad_smul _ _ _ }, fun f => rfl⟩

/-! ### Fields -/

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Transports SmallFieldBlocks SFBounds

omit [NeZero N] in
/-- `Ad` is continuous in the transformation and the matrix. -/
lemma continuous_Ad_comp {X : Type*} [TopologicalSpace X] {W : X → GLN} {M : X → Mat} (hW : Continuous W)
    (hM : Continuous M) : Continuous fun q => Ad (W q) (M q) := by
  unfold Ad
  exact ((Units.continuous_val.comp hW).mul hM).mul (Units.continuous_val.comp hW.inv)

omit [NeZero N] in
/-- The moves `A' ↦ e^{iA'}U` of a configuration are continuous. -/
lemma continuous_moveC_right {n : ℕ} (U : Config N n) :
    Continuous fun A' : Form1 N n => AverageHolo.moveC U A' := by
  refine continuous_pi fun μ => continuous_pi fun x => ?_
  have h : Continuous fun A' : Form1 N n => A' μ x := (continuous_apply x).comp (continuous_apply μ)
  have h1 : Continuous fun A' : Form1 N n => Complex.I • A' μ x := h.const_smul Complex.I
  have h2 : Continuous fun A' : Form1 N n => expU (Complex.I • A' μ x) := RetainedUnit.continuous_expU.comp h1
  exact h2.mul continuous_const

/-- The value part of `N_y` at a site, as a function of the configuration and the field. -/
def fieldVal (y : Bp S) (x : Fine) (U : Cfg) (u : F1) : ℝ :=
  (a0 S * aB S y)⁻¹ * ‖fun i => u i x‖ + ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖

/-- The Hölder part of `N_y` at a pair, a path and a component. -/
def fieldHol (β : ℝ) (y : Bp S) (q : ((Fin 4 × Fin 4) × Fine × Fine) × List (Bond (SequenceAverages.N0 S)))
    (U : Cfg) (u : F1) : ℝ :=
  ((Blocks.d1 q.1.2.1 q.1.2.2 : ℝ) / aB S y) ^ (-β) *
    ‖Ad (U.hol q.2) (Dfw (a0 S : ℂ) U q.1.1.2 (u q.1.1.1) q.1.2.2) - Dfw (a0 S : ℂ) U q.1.1.2 (u q.1.1.1) q.1.2.1‖

/-- The pairs, paths and components of the Hölder part of `N_y`. -/
def fieldHolSet (y : Bp S) (q : ((Fin 4 × Fin 4) × Fine × Fine) × List (Bond (SequenceAverages.N0 S))) : Prop :=
  Blocks.dinf q.1.2.1 y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ Blocks.dinf q.1.2.2 y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
    q.1.2.1 ≠ q.1.2.2 ∧ IsShortest q.1.2.1 q.1.2.2 q.2

omit [NeZero N] in
lemma fieldHolSet_finite (y : Bp S) : {q | fieldHolSet (S := S) y q}.Finite := by
  classical
  let D0 : ℕ := Finset.univ.sup fun p : Fine × Fine => Blocks.d1 p.1 p.2
  refine (Set.finite_univ.prod (List.finite_length_le (Bond (SequenceAverages.N0 S)) D0)).subset ?_
  rintro q ⟨-, -, -, hγ⟩
  refine ⟨Set.mem_univ _, ?_⟩
  show q.2.length ≤ D0
  rw [hγ.2.2]
  exact Finset.le_sup (f := fun p : Fine × Fine => Blocks.d1 p.1 p.2) (Finset.mem_univ (q.1.2.1, q.1.2.2))

omit [NeZero N] in
/-- **`N_y` as a sum of two suprema over finite sets.** -/
lemma fieldKind1_blk_eq (β : ℝ) (U : Cfg) (u : F1) (y : Bp S) :
    (fieldKind1 (N := N) (S := S) β).blk U u y =
      sSup {t | ∃ x, x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = fieldVal y x U u} +
        sSup {t | ∃ q, fieldHolSet (S := S) y q ∧ t = fieldHol β y q U u} := by
  simp only [fieldKind1, retainedBlockNorm]
  congr 1
  apply congrArg
  ext t
  constructor
  · rintro ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩
    exact ⟨((j, x, x'), γ), ⟨h1, h2, h3, h4⟩, rfl⟩
  · rintro ⟨⟨⟨j, x, x'⟩, γ⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩

omit [NeZero N] in
lemma Dfw_add (U : Cfg) (μ : Fin 4) (l l' : Form0 N (SequenceAverages.N0 S)) :
    Dfw (a0 S : ℂ) U μ (l + l') = Dfw (a0 S : ℂ) U μ l + Dfw (a0 S : ℂ) U μ l' := by
  funext x
  simp only [Dfw, Pi.add_apply, Ad_add]
  rw [← smul_add]
  congr 1
  abel

omit [NeZero N] in
lemma fieldVal_nonneg (y : Bp S) (x : Fine) (U : Cfg) (u : F1) : 0 ≤ fieldVal y x U u :=
  add_nonneg (mul_nonneg (inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le) (norm_nonneg _)) (norm_nonneg _)

omit [NeZero N] in
lemma fieldHol_nonneg (β : ℝ) (y : Bp S) (q : ((Fin 4 × Fin 4) × Fine × Fine) × List (Bond (SequenceAverages.N0 S)))
    (U : Cfg) (u : F1) : 0 ≤ fieldHol β y q U u :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (aB_pos S y).le) _) (norm_nonneg _)

omit [NeZero N] in
lemma Dfw_field_add (U : Cfg) (u v : F1) (x : Fine) :
    (fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 ((u + v) j.1) x) =
      (fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x) + fun j => Dfw (a0 S : ℂ) U j.2 (v j.1) x := by
  funext j
  simp only [Pi.add_apply, Dfw_add]

omit [NeZero N] in
lemma fieldVal_add_le (y : Bp S) (x : Fine) (U : Cfg) (u v : F1) :
    fieldVal y x U (u + v) ≤ fieldVal y x U u + fieldVal y x U v := by
  unfold fieldVal
  have hc : 0 ≤ (a0 S * aB S y)⁻¹ := inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le
  have h1 : ‖fun i => (u + v) i x‖ ≤ ‖fun i => u i x‖ + ‖fun i => v i x‖ := by
    rw [show (fun i => (u + v) i x) = (fun i => u i x) + fun i => v i x from rfl]
    exact norm_add_le _ _
  have h2 := norm_add_le (fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x)
    (fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (v j.1) x)
  rw [Dfw_field_add]
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  linarith only [h2, h3]

omit [NeZero N] in
lemma fieldHol_add_le (β : ℝ) (y : Bp S) (q : ((Fin 4 × Fin 4) × Fine × Fine) × List (Bond (SequenceAverages.N0 S)))
    (U : Cfg) (u v : F1) : fieldHol β y q U (u + v) ≤ fieldHol β y q U u + fieldHol β y q U v := by
  unfold fieldHol
  have hc : 0 ≤ ((Blocks.d1 q.1.2.1 q.1.2.2 : ℝ) / aB S y) ^ (-β) :=
    Real.rpow_nonneg (div_nonneg (by positivity) (aB_pos S y).le) _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have e : Ad (U.hol q.2) (Dfw (a0 S : ℂ) U q.1.1.2 ((u + v) q.1.1.1) q.1.2.2) -
      Dfw (a0 S : ℂ) U q.1.1.2 ((u + v) q.1.1.1) q.1.2.1 =
      (Ad (U.hol q.2) (Dfw (a0 S : ℂ) U q.1.1.2 (u q.1.1.1) q.1.2.2) - Dfw (a0 S : ℂ) U q.1.1.2 (u q.1.1.1) q.1.2.1) +
      (Ad (U.hol q.2) (Dfw (a0 S : ℂ) U q.1.1.2 (v q.1.1.1) q.1.2.2) - Dfw (a0 S : ℂ) U q.1.1.2 (v q.1.1.1) q.1.2.1) := by
    simp only [Pi.add_apply, Dfw_add, Ad_add]
    abel
  rw [e]
  exact norm_add_le _ _

omit [NeZero N] in
/-- **The block norm `N_y` of fields is a seminorm kind.** -/
theorem fieldKind1_isSeminormKind (β : ℝ) : (fieldKind1 (N := N) (S := S) β).IsSeminormKind where
  add_le U f g y := by
    rw [fieldKind1_blk_eq, fieldKind1_blk_eq, fieldKind1_blk_eq]
    have h1 := sSup_finite_add_le (P := fun x => x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (Set.toFinite _)
      (fun x u => fieldVal y x U u) (fun x u => fieldVal_nonneg y x U u) (fun x u v => fieldVal_add_le y x U u v) f g
    have h2 := sSup_finite_add_le (fieldHolSet_finite y) (fun q u => fieldHol β y q U u)
      (fun q u => fieldHol_nonneg β y q U u) (fun q u v => fieldHol_add_le β y q U u v) f g
    linarith only [h1, h2]
  cont U y := by
    have hD : ∀ (i μ : Fin 4) (x : Fine), Continuous fun u : F1 => Dfw (a0 S : ℂ) U μ (u i) x := fun i μ x => by
      simp only [Dfw]
      have h2 : Continuous fun u : F1 => u i (x + unit _ μ) := (continuous_apply _).comp (continuous_apply i)
      have h3 : Continuous fun u : F1 => u i x := (continuous_apply x).comp (continuous_apply i)
      exact (continuous_const (y := ((a0 S : ℂ))⁻¹)).smul ((continuous_Ad_comp continuous_const h2).sub h3)
    simp_rw [fieldKind1_blk_eq]
    refine (continuous_sSup_finite (Set.toFinite _) (fun x u => fieldVal y x U u) fun x => ?_).add
      (continuous_sSup_finite (fieldHolSet_finite y) (fun q u => fieldHol β y q U u) fun q => ?_)
    · have hn1 : Continuous fun u : F1 => ‖fun i => u i x‖ :=
        (continuous_pi fun i => (continuous_apply x).comp (continuous_apply i)).norm
      have hn2 : Continuous fun u : F1 => ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖ :=
        (continuous_pi fun j : Fin 4 × Fin 4 => hD j.1 j.2 x).norm
      exact (continuous_const.mul hn1).add hn2
    · have hA : Continuous fun u : F1 =>
          Ad (U.hol q.2) (Dfw (a0 S : ℂ) U q.1.1.2 (u q.1.1.1) q.1.2.2) - Dfw (a0 S : ℂ) U q.1.1.2 (u q.1.1.1) q.1.2.1 :=
        (continuous_Ad_comp continuous_const (hD _ _ _)).sub (hD _ _ _)
      exact continuous_const.mul hA.norm
  cont_move U f y := by
    have hm : Continuous fun A' : F1 => AverageHolo.moveC U A' :=
      continuous_moveC_right U
    have hD : ∀ (i μ : Fin 4) (x : Fine), Continuous fun A' : F1 =>
        Dfw (a0 S : ℂ) (AverageHolo.moveC U A') μ (f i) x := fun i μ x => by
      simp only [Dfw]
      have h1 : Continuous fun A' : F1 => AverageHolo.moveC U A' μ x :=
        (continuous_apply x).comp ((continuous_apply μ).comp hm)
      exact (continuous_const (y := ((a0 S : ℂ))⁻¹)).smul ((continuous_Ad_comp h1 continuous_const).sub continuous_const)
    simp_rw [fieldKind1_blk_eq]
    refine (continuous_sSup_finite (Set.toFinite _) (fun x A' => fieldVal y x (AverageHolo.moveC U A') f)
      fun x => ?_).add
      (continuous_sSup_finite (fieldHolSet_finite y) (fun q A' => fieldHol β y q (AverageHolo.moveC U A') f)
        fun q => ?_)
    · have hn2 : Continuous fun A' : F1 =>
          ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) (AverageHolo.moveC U A') j.2 (f j.1) x‖ :=
        (continuous_pi fun j : Fin 4 × Fin 4 => hD j.1 j.2 x).norm
      exact continuous_const.add hn2
    · have hh : Continuous fun A' : F1 => (AverageHolo.moveC U A').hol q.2 :=
        (RetainedUnit.continuous_hol q.2).comp hm
      have hA : Continuous fun A' : F1 =>
          Ad ((AverageHolo.moveC U A').hol q.2) (Dfw (a0 S : ℂ) (AverageHolo.moveC U A') q.1.1.2 (f q.1.1.1) q.1.2.2) -
            Dfw (a0 S : ℂ) (AverageHolo.moveC U A') q.1.1.2 (f q.1.1.1) q.1.2.1 :=
        (continuous_Ad_comp hh (hD _ _ _)).sub (hD _ _ _)
      exact continuous_const.mul hA.norm
  dom := by
    refine ⟨∑ y : Bp S, a0 S * aB S y, fun U f => ?_⟩
    have hb0 : ∀ y, 0 ≤ (fieldKind1 (N := N) (S := S) β).blk U f y := fun y => by
      rw [fieldKind1_blk_eq]
      exact add_nonneg (Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact fieldVal_nonneg y x U f))
        (Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact fieldHol_nonneg β y q U f))
    have hC0 : 0 ≤ ∑ y : Bp S, a0 S * aB S y :=
      Finset.sum_nonneg fun y _ => (mul_pos (a0_pos S) (aB_pos S y)).le
    have hS0 : 0 ≤ ∑ y, (fieldKind1 (N := N) (S := S) β).blk U f y := Finset.sum_nonneg fun y _ => hb0 y
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)).2 fun μ =>
      (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)).2 fun x => ?_
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hxb : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := mem_blk_bc S x
    have hT := field_term_le U β f y hxb
    have hpos : 0 < a0 S * aB S y := mul_pos (a0_pos S) (aB_pos S y)
    have h1 : (a0 S * aB S y)⁻¹ * ‖fun i => f i x‖ ≤ (fieldKind1 (N := N) (S := S) β).blk U f y :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) hT
    have h2 : ‖fun i => f i x‖ ≤ a0 S * aB S y * (fieldKind1 (N := N) (S := S) β).blk U f y := by
      rwa [inv_mul_le_iff₀ hpos] at h1
    have h3 : a0 S * aB S y ≤ ∑ y : Bp S, a0 S * aB S y :=
      Finset.single_le_sum (f := fun y : Bp S => a0 S * aB S y) (fun y _ => (mul_pos (a0_pos S) (aB_pos S y)).le)
        (Finset.mem_univ y)
    have h4 : (fieldKind1 (N := N) (S := S) β).blk U f y ≤ ∑ y, (fieldKind1 (N := N) (S := S) β).blk U f y :=
      Finset.single_le_sum (f := fun y => (fieldKind1 (N := N) (S := S) β).blk U f y) (fun y _ => hb0 y)
        (Finset.mem_univ y)
    calc ‖f μ x‖ ≤ ‖fun i => f i x‖ := norm_le_pi_norm (fun i => f i x) μ
      _ ≤ a0 S * aB S y * (fieldKind1 (N := N) (S := S) β).blk U f y := h2
      _ ≤ (∑ y : Bp S, a0 S * aB S y) * ∑ y, (fieldKind1 (N := N) (S := S) β).blk U f y :=
        mul_le_mul h3 h4 (hb0 y) hC0
  rest_rest X Y f hXY := by
    funext μ x
    classical
    simp only [fieldKind1]
    by_cases h1 : x ∈ X
    · simp [h1, hXY h1]
    · simp [h1]
  act_clm u := ⟨LinearMap.toContinuousLinearMap
    { toFun := (fieldKind1 (N := N) (S := S) β).act u
      map_add' := fun f g => funext fun μ => funext fun x => Ad_add _ _ _
      map_smul' := fun a f => funext fun μ => funext fun x => Ad_smul _ _ _ }, fun f => rfl⟩

/-! ### Sources in divergence form -/

omit [NeZero N] in
lemma supSet_nonneg_v {ι : Type*} [Fintype ι] (F : ι → Fine → Mat) (X : Set Fine) : 0 ≤ supSet F X :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _)

omit [NeZero N] in
lemma supSet_add_le {ι : Type*} [Fintype ι] (F G : ι → Fine → Mat) (X : Set Fine) :
    supSet (F + G) X ≤ supSet F X + supSet G X :=
  sSup_finite_add_le (P := fun x => x ∈ X) (Set.toFinite _) (fun x (H : ι → Fine → Mat) => ‖fun i => H i x‖)
    (fun _ _ => norm_nonneg _) (fun x H H' => norm_add_le (fun i => H i x) (fun i => H' i x)) F G

omit [NeZero N] in
lemma le_supSet_v {ι : Type*} [Fintype ι] (F : ι → Fine → Mat) {X : Set Fine} {x : Fine} (hx : x ∈ X) :
    ‖fun i => F i x‖ ≤ supSet F X :=
  le_sSup_finite (P := fun x => x ∈ X) (Set.toFinite _) (fun x => ‖fun i => F i x‖) hx

omit [NeZero N] in
lemma continuous_supSet {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X] (Φ : X → ι → Fine → Mat)
    (hΦ : ∀ i x, Continuous fun f => Φ f i x) (Y : Set Fine) : Continuous fun f => supSet (Φ f) Y := by
  refine continuous_sSup_finite (P := fun x => x ∈ Y) (Set.toFinite _) (fun x f => ‖fun i => Φ f i x‖) fun x => ?_
  have h : Continuous fun f => fun i => Φ f i x := continuous_pi fun i => hΦ i x
  exact h.norm

/-- The term of the Hölder modulus at a pair, a path and a component. -/
def holTerm {ι : Type*} (β : ℝ) (y : Bp S) (q : (ι × Fine × Fine) × List (Bond (SequenceAverages.N0 S)))
    (U : Cfg) (F : ι → Fine → Mat) : ℝ :=
  ((Blocks.d1 q.1.2.1 q.1.2.2 : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol q.2) (F q.1.1 q.1.2.2) - F q.1.1 q.1.2.1‖

/-- The pairs of the window, the paths and the components of the Hölder modulus. -/
def holSet {ι : Type*} (y : Bp S) (q : (ι × Fine × Fine) × List (Bond (SequenceAverages.N0 S))) : Prop :=
  q.1.2.1 ∈ blockTilde y ∧ q.1.2.2 ∈ blockTilde y ∧ q.1.2.1 ≠ q.1.2.2 ∧ IsShortest q.1.2.1 q.1.2.2 q.2

omit [NeZero N] in
lemma holSet_finite {ι : Type*} [Finite ι] (y : Bp S) : {q | holSet (ι := ι) (S := S) y q}.Finite := by
  classical
  let D0 : ℕ := Finset.univ.sup fun p : Fine × Fine => Blocks.d1 p.1 p.2
  refine (Set.finite_univ.prod (List.finite_length_le (Bond (SequenceAverages.N0 S)) D0)).subset ?_
  rintro q ⟨-, -, -, hγ⟩
  refine ⟨Set.mem_univ _, ?_⟩
  show q.2.length ≤ D0
  rw [hγ.2.2]
  exact Finset.le_sup (f := fun p : Fine × Fine => Blocks.d1 p.1 p.2) (Finset.mem_univ (q.1.2.1, q.1.2.2))

omit [NeZero N] in
lemma localHolder_eq {ι : Type*} (U : Cfg) (β : ℝ) (F : ι → Fine → Mat) (y : Bp S) :
    localHolder U β F y = sSup {t | ∃ q, holSet (S := S) y q ∧ t = holTerm β y q U F} := by
  unfold localHolder
  apply congrArg
  ext t
  constructor
  · rintro ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩
    exact ⟨((j, x, x'), γ), ⟨h1, h2, h3, h4⟩, rfl⟩
  · rintro ⟨⟨⟨j, x, x'⟩, γ⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩

omit [NeZero N] in
lemma holTerm_nonneg {ι : Type*} (β : ℝ) (y : Bp S) (q : (ι × Fine × Fine) × List (Bond (SequenceAverages.N0 S)))
    (U : Cfg) (F : ι → Fine → Mat) : 0 ≤ holTerm β y q U F :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (aB_pos S y).le) _) (norm_nonneg _)

omit [NeZero N] in
lemma localHolder_add_le {ι : Type*} [Finite ι] (U : Cfg) (β : ℝ) (F G : ι → Fine → Mat) (y : Bp S) :
    localHolder U β (F + G) y ≤ localHolder U β F y + localHolder U β G y := by
  rw [localHolder_eq, localHolder_eq, localHolder_eq]
  refine sSup_finite_add_le (holSet_finite y) (fun q H => holTerm β y q U H) (fun q H => holTerm_nonneg β y q U H)
    (fun q H H' => ?_) F G
  unfold holTerm
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg (by positivity) (aB_pos S y).le) _)
  have e : Ad (U.hol q.2) ((H + H') q.1.1 q.1.2.2) - (H + H') q.1.1 q.1.2.1 =
      (Ad (U.hol q.2) (H q.1.1 q.1.2.2) - H q.1.1 q.1.2.1) + (Ad (U.hol q.2) (H' q.1.1 q.1.2.2) - H' q.1.1 q.1.2.1) := by
    simp only [Pi.add_apply, Ad_add]
    abel
  rw [e]
  exact norm_add_le _ _

omit [NeZero N] in
lemma continuous_localHolder {ι : Type*} [Finite ι] {X : Type*} [TopologicalSpace X] (β : ℝ) (y : Bp S)
    (V : X → Cfg) (hV : Continuous V) (Φ : X → ι → Fine → Mat) (hΦ : ∀ i x, Continuous fun f => Φ f i x) :
    Continuous fun f => localHolder (V f) β (Φ f) y := by
  simp_rw [localHolder_eq]
  refine continuous_sSup_finite (holSet_finite y) (fun q f => holTerm β y q (V f) (Φ f)) fun q => ?_
  have hh : Continuous fun f => (V f).hol q.2 := (RetainedUnit.continuous_hol q.2).comp hV
  have hA : Continuous fun f => Ad ((V f).hol q.2) (Φ f q.1.1 q.1.2.2) - Φ f q.1.1 q.1.2.1 :=
    (continuous_Ad_comp hh (hΦ _ _)).sub (hΦ _ _)
  exact continuous_const.mul hA.norm

local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **The block norm of sources in divergence form is a seminorm kind.** -/
theorem divKind_isSeminormKind (β : ℝ) : (divKind (N := N) (S := S) β).IsSeminormKind where
  add_le U s s' y := by
    show supSet (s + s').2.2 (blockOf y : Set Fine) + (a0 S * aB S y)⁻¹ *
        (supSet (fun i : Fin 4 × Fin 4 => (s + s').1 i.1 i.2) (blockTilde y) +
          localHolder U β (fun i : Fin 4 × Fin 4 => (s + s').1 i.1 i.2) y +
          supSet (fun _ : Unit => (s + s').2.1) (blockTilde y) + localHolder U β (fun _ : Unit => (s + s').2.1) y) ≤
      (supSet s.2.2 (blockOf y : Set Fine) + (a0 S * aB S y)⁻¹ *
        (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
          localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
          supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y)) +
      (supSet s'.2.2 (blockOf y : Set Fine) + (a0 S * aB S y)⁻¹ *
        (supSet (fun i : Fin 4 × Fin 4 => s'.1 i.1 i.2) (blockTilde y) +
          localHolder U β (fun i : Fin 4 × Fin 4 => s'.1 i.1 i.2) y +
          supSet (fun _ : Unit => s'.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s'.2.1) y))
    have hc : 0 ≤ (a0 S * aB S y)⁻¹ := inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le
    have h1 := supSet_add_le s.2.2 s'.2.2 (blockOf y : Set Fine)
    have h2 := supSet_add_le (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (fun i : Fin 4 × Fin 4 => s'.1 i.1 i.2)
      (blockTilde y)
    have h3 := localHolder_add_le U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (fun i : Fin 4 × Fin 4 => s'.1 i.1 i.2) y
    have h4 := supSet_add_le (fun _ : Unit => s.2.1) (fun _ : Unit => s'.2.1) (blockTilde y)
    have h5 := localHolder_add_le U β (fun _ : Unit => s.2.1) (fun _ : Unit => s'.2.1) y
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h2 h3) h4) h5) hc
    have e1 : (s + s').2.2 = s.2.2 + s'.2.2 := rfl
    have e2 : (fun i : Fin 4 × Fin 4 => (s + s').1 i.1 i.2) =
        (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) + fun i : Fin 4 × Fin 4 => s'.1 i.1 i.2 := rfl
    have e3 : (fun _ : Unit => (s + s').2.1) = (fun _ : Unit => s.2.1) + fun _ : Unit => s'.2.1 := rfl
    rw [e1, e2, e3]
    nlinarith only [h1, h6]
  cont U y := by
    refine (continuous_supSet (fun s : Src => s.2.2) (fun i x => ?_) _).add (continuous_const.mul
      ((((continuous_supSet (fun s : Src => fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (fun i x => ?_) _).add
        (continuous_localHolder β y (fun _ : Src => U) continuous_const
          (fun s : Src => fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (fun i x => ?_))).add
        (continuous_supSet (fun s : Src => fun _ : Unit => s.2.1) (fun i x => ?_) _)).add
        (continuous_localHolder β y (fun _ : Src => U) continuous_const (fun s : Src => fun _ : Unit => s.2.1)
          (fun i x => ?_))))
    · exact (continuous_apply x).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
    · exact (continuous_apply x).comp ((continuous_apply i.2).comp ((continuous_apply i.1).comp continuous_fst))
    · exact (continuous_apply x).comp ((continuous_apply i.2).comp ((continuous_apply i.1).comp continuous_fst))
    · exact (continuous_apply x).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply x).comp (continuous_fst.comp continuous_snd)
  cont_move U s y := by
    have hm := continuous_moveC_right (N := N) U
    refine continuous_const.add (continuous_const.mul
      (((continuous_const.add (continuous_localHolder β y _ hm (fun _ : F1 => fun i : Fin 4 × Fin 4 => s.1 i.1 i.2)
        (fun i x => continuous_const))).add continuous_const).add
        (continuous_localHolder β y _ hm (fun _ : F1 => fun _ : Unit => s.2.1) (fun i x => continuous_const))))
  dom := by
    refine ⟨∑ y : Bp S, (1 + a0 S * aB S y), fun U s => ?_⟩
    have hb0 : ∀ y, 0 ≤ (divKind (N := N) (S := S) β).blk U s y := fun y => divKind_blk_nonneg β U s y
    have hC0 : 0 ≤ ∑ y : Bp S, (1 + a0 S * aB S y) :=
      Finset.sum_nonneg fun y _ => add_nonneg zero_le_one (mul_pos (a0_pos S) (aB_pos S y)).le
    have hS0 : 0 ≤ ∑ y, (divKind (N := N) (S := S) β).blk U s y := Finset.sum_nonneg fun y _ => hb0 y
    -- every value at a site is bounded by the block norm at the determining point of the site
    have key : ∀ x : Fine, ∀ v : ℝ, (v ≤ supSet s.2.2 (blockOf (bcB S x) : Set Fine) ∨
        v ≤ supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde (bcB S x)) +
          supSet (fun _ : Unit => s.2.1) (blockTilde (bcB S x))) →
        v ≤ (∑ y : Bp S, (1 + a0 S * aB S y)) * ∑ y, (divKind (N := N) (S := S) β).blk U s y := by
      intro x v hv
      set y := bcB S x
      have hpos : 0 < a0 S * aB S y := mul_pos (a0_pos S) (aB_pos S y)
      have hc : 0 ≤ (a0 S * aB S y)⁻¹ := inv_nonneg.2 hpos.le
      have hH1 := localHolder_nonneg U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y
      have hH2 := localHolder_nonneg U β (fun _ : Unit => s.2.1) y
      have hK := supSet_nonneg_v (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y)
      have hψ := supSet_nonneg_v (fun _ : Unit => s.2.1) (blockTilde y)
      set T := supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
            localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
            supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y with hTdef
      have hblk : (divKind (N := N) (S := S) β).blk U s y = supSet s.2.2 (blockOf y : Set Fine) +
          (a0 S * aB S y)⁻¹ * T := rfl
      have hT0 : 0 ≤ T := by linarith only [hK, hH1, hψ, hH2]
      have hcT : 0 ≤ (a0 S * aB S y)⁻¹ * T := mul_nonneg hc hT0
      have hle1 : 1 * (divKind (N := N) (S := S) β).blk U s y ≤
          (1 + a0 S * aB S y) * (divKind (N := N) (S := S) β).blk U s y :=
        mul_le_mul_of_nonneg_right (by linarith only [hpos]) (hb0 y)
      have hv' : v ≤ (1 + a0 S * aB S y) * (divKind (N := N) (S := S) β).blk U s y := by
        rcases hv with hv | hv
        · have h1 : supSet s.2.2 (blockOf y : Set Fine) ≤ (divKind (N := N) (S := S) β).blk U s y := by
            rw [hblk]; linarith only [hcT]
          linarith only [hv, h1, hle1]
        · have hTb : T = a0 S * aB S y * ((a0 S * aB S y)⁻¹ * T) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
          have hp := supSet_nonneg_v s.2.2 (blockOf y : Set Fine)
          have h1 : (a0 S * aB S y)⁻¹ * T ≤ (divKind (N := N) (S := S) β).blk U s y := by
            rw [hblk]; linarith only [hp]
          have h2 : a0 S * aB S y * ((a0 S * aB S y)⁻¹ * T) ≤
              a0 S * aB S y * (divKind (N := N) (S := S) β).blk U s y :=
            mul_le_mul_of_nonneg_left h1 hpos.le
          have h3 : v ≤ T := by linarith only [hv, hH1, hH2]
          have h4 : a0 S * aB S y * (divKind (N := N) (S := S) β).blk U s y ≤
              (1 + a0 S * aB S y) * (divKind (N := N) (S := S) β).blk U s y := by
            have := hb0 y
            nlinarith only [this]
          linarith only [h2, h3, h4, hTb]
      have h3 : 1 + a0 S * aB S y ≤ ∑ y : Bp S, (1 + a0 S * aB S y) :=
        Finset.single_le_sum (f := fun y : Bp S => 1 + a0 S * aB S y)
          (fun y _ => add_nonneg zero_le_one (mul_pos (a0_pos S) (aB_pos S y)).le) (Finset.mem_univ y)
      have h4 : (divKind (N := N) (S := S) β).blk U s y ≤ ∑ y, (divKind (N := N) (S := S) β).blk U s y :=
        Finset.single_le_sum (f := fun y => (divKind (N := N) (S := S) β).blk U s y) (fun y _ => hb0 y)
          (Finset.mem_univ y)
      exact hv'.trans (mul_le_mul h3 h4 (hb0 y) hC0)
    have hT : ∀ x : Fine, x ∈ blockTilde (bcB S x) := fun x => blockOf_sub_tilde _ (mem_blockOf_bcB x)
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)).2 fun μ =>
        (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)).2 fun ν =>
          (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)).2 fun x => key x _ (Or.inr ?_)
      have h1 : ‖s.1 μ ν x‖ ≤ ‖fun i : Fin 4 × Fin 4 => s.1 i.1 i.2 x‖ :=
        norm_le_pi_norm (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2 x) (μ, ν)
      have h2 := le_supSet_v (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (hT x)
      have h3 := supSet_nonneg_v (fun _ : Unit => s.2.1) (blockTilde (bcB S x))
      linarith only [h1, h2, h3]
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)).2 fun x => key x _ (Or.inr ?_)
      have h1 : ‖s.2.1 x‖ ≤ ‖fun _ : Unit => s.2.1 x‖ := norm_le_pi_norm (fun _ : Unit => s.2.1 x) ()
      have h2 := le_supSet_v (fun _ : Unit => s.2.1) (hT x)
      have h3 := supSet_nonneg_v (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde (bcB S x))
      linarith only [h1, h2, h3]
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)).2 fun μ =>
        (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hS0)).2 fun x => key x _ (Or.inl ?_)
      exact (norm_le_pi_norm (fun μ => s.2.2 μ x) μ).trans (le_supSet_v s.2.2 (mem_blockOf_bcB x))
  rest_rest X Y s hXY := by
    classical
    simp only [divKind]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext μ ν x
      by_cases h : x ∈ X
      · simp [h, hXY h]
      · simp [h]
    · funext x
      by_cases h : x ∈ X
      · simp [h, hXY h]
      · simp [h]
    · funext μ x
      by_cases h : x ∈ X
      · simp [h, hXY h]
      · simp [h]
  act_clm u := ⟨LinearMap.toContinuousLinearMap
    { toFun := (divKind (N := N) (S := S) β).act u
      map_add' := fun s s' => Prod.ext (funext fun μ => funext fun ν => funext fun x => Ad_add _ _ _)
        (Prod.ext (funext fun x => Ad_add _ _ _) (funext fun μ => funext fun x => Ad_add _ _ _))
      map_smul' := fun a s => Prod.ext (funext fun μ => funext fun ν => funext fun x => Ad_smul _ _ _)
        (Prod.ext (funext fun x => Ad_smul _ _ _) (funext fun μ => funext fun x => Ad_smul _ _ _)) }, fun s => rfl⟩

end WalkFamilies
end CoreLean

end
