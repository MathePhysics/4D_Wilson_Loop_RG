module

public import CoreLean.ParamLocF

@[expose] public section

/-!
# `prop:parameter-field`(iv): the quadratic average on a component

The quadratic average `𝖢^{(2)}` at a row reads the configuration on the cube of its initial point and its arguments on
the support of the row (`C2_congr_support`). For a single form `e` at a bond starting in `C`, the rows of the quadratic
average with `e` as one argument vanish off `C`, and agree on `C` for configurations which agree on the bonds of `C`
and arguments with equal `C`-parts (`quadRows_single`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds SFLocality BlockFormDirichlet BlockFormDirichlet.LayerBump
  RetainedVariational MultiscaleAverages

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- **The quadratic average at a row reads the configuration on the cube of its initial point.** -/
theorem C2_row_congr_config {Z : Set Torus} (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V V' : Cfg) (b : retainedTripleSetRows Z)
    (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube b.val.val.2.1) i → V i x = V' i x) (A B : Forms) :
    C2 S (fun _ => True) logUnit V A B b.val = C2 S (fun _ => True) logUnit V' A B b.val := by
  have hCone := row_cone hn hRM b hV
  have hRem : remMap S (fun _ => True) logUnit V b.val = remMap S (fun _ => True) logUnit V' b.val :=
    funext fun W => retained_pair_Bseq_local V V' (aC S • W) hn _ _ _ hCone
  change (((2 * b.val.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logUnit V b.val)) 0 A B =
    (((2 * b.val.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logUnit V' b.val)) 0 A B
  rw [hRem]

omit [NeZero N] in
/-- A single form at a bond vanishes at the other bonds. -/
theorem single1_ne {μ i : Fin 4} {z w : Fine} (h : w ≠ z) (Y : Mat) : single1 μ z Y i w = 0 := by
  unfold single1
  by_cases hi : i = μ
  · subst hi; simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hi]

/-- **The rows of the quadratic average with a single form at a bond of `C`.** -/
theorem quadRows_single {Z C : Set Torus} (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcubeP : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∈ C → ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∈ C)
    (hcubeQ : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∉ C → ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∉ C)
    (V V' : Cfg) (hV : ∀ i x, S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → V' i x = V i x)
    (h2 : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logUnit V b.val) 0)
    (h2' : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logUnit V' b.val) 0)
    (x x' : Forms) (hxx : WalkFamilies.formP C x = WalkFamilies.formP C x') {μ : Fin 4} {z : Fine}
    (hz : S.ef z ∈ C) (Y : Mat) :
    retainedTripleSetQuadratic Z V x (single1 μ z Y) = retainedTripleSetQuadratic Z V' x' (single1 μ z Y) ∧
      retainedTripleSetQuadratic Z V (single1 μ z Y) x = retainedTripleSetQuadratic Z V' (single1 μ z Y) x' := by
  have hsupp : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∈ C → ∀ e ∈ layerAverageSupport S b.val,
      x e.2 e.1 = x' e.2 e.1 := fun b hb e he => by
    have hC := hcubeP b hb e.1 (support_mem_cube hRM b he)
    have := congrFun (congrFun hxx e.2) e.1
    simpa only [WalkFamilies.formP, hC, ite_true] using this
  have hzero : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∉ C → ∀ e ∈ layerAverageSupport S b.val,
      single1 μ z Y e.2 e.1 = (0 : Forms) e.2 e.1 := fun b hb e he => by
    have hC : S.ef e.1 ∉ C := hcubeQ b hb e.1 (support_mem_cube hRM b he)
    exact single1_ne (fun h : e.1 = z => hC (by rw [h]; exact hz)) Y
  have hVc : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∈ C →
      ∀ i y, y ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube b.val.val.2.1) i → V i y = V' i y :=
    fun b hb i y hy => (hV i y (hcubeP b hb y hy.1) (hcubeP b hb _ hy.2)).symm
  constructor
  · funext b
    show C2 S (fun _ => True) logUnit V x (single1 μ z Y) b.val =
      C2 S (fun _ => True) logUnit V' x' (single1 μ z Y) b.val
    by_cases hb : b.val.val.2.1 ∈ C
    · rw [C2_row_congr_config hn hRM V V' b (hVc b hb)]
      exact C2_congr_support S V' b.val hn (h2' b) _ _ _ _ (hsupp b hb) (fun _ _ => rfl)
    · rw [C2_congr_support S V b.val hn (h2 b) x _ x 0 (fun _ _ => rfl) (hzero b hb),
        C2_congr_support S V' b.val hn (h2' b) x' _ x' 0 (fun _ _ => rfl) (hzero b hb), map_zero, map_zero]
  · funext b
    show C2 S (fun _ => True) logUnit V (single1 μ z Y) x b.val =
      C2 S (fun _ => True) logUnit V' (single1 μ z Y) x' b.val
    by_cases hb : b.val.val.2.1 ∈ C
    · rw [C2_row_congr_config hn hRM V V' b (hVc b hb)]
      exact C2_congr_support S V' b.val hn (h2' b) _ _ _ _ (fun _ _ => rfl) (hsupp b hb)
    · rw [C2_congr_support S V b.val hn (h2 b) _ x 0 x (hzero b hb) (fun _ _ => rfl),
        C2_congr_support S V' b.val hn (h2' b) _ x' 0 x' (hzero b hb) (fun _ _ => rfl), map_zero, map_zero]
      rfl

end CoreLean.WalkLocal
