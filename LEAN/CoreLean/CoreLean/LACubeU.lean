module

public import CoreLean.CubeBase
public import CoreLean.DetPolymers
public import CoreLean.LAChartTransport
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LATripleTransport
public import CoreLean.GridDom1
public import CoreLean.LADirFixed

@[expose] public section

/-! # The gauges of contours under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps ("the gauge of a cube is formed from the
configuration on `□₀`, from the base site, and from the minimal sequence of `□₀`"): the gauge `u` of contours of
`lem:cube-gauge`(ii) is the holonomy of the configuration along the tree of straight segments from a corner `x₀`
(`treeGauge`, `treeHol`, `lineProd`). For a corner in `X` whose box of the side `K` lies in `X`, `K` small in both
tori, and configurations agreeing at corresponding sites of `X`, the grid map carries the points of the box
(`map_pt`), the segments (`lineProd_map`), the holonomies (`treeHol_map`), and the gauges of contours
(`treeGauge_map`).
* `pt_eq_ofs`, `map_pt`, `lineProd_map`, `treeHol_map`, `treeGauge_map`, `cubeU_map`, `gauge_cubeU_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths

variable {N : ℕ}

/-- The points of the box from `x₀` are offsets. -/
lemma pt_eq_ofs {n : ℕ} [NeZero n] (x₀ : Site n) (m : Fin 4 → ℕ) :
    CoreLean.pt x₀ m = ofs x₀ (fun ν => (m ν : ℤ)) := by
  funext ν
  simp [CoreLean.pt, ofs]

namespace WGrid

variable (G : WGrid) [G.DirFixed]

/-- **The points of the box from a corner are carried.** -/
lemma map_pt {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X) {m : Fin 4 → ℕ}
    (hm : CoreLean.pt x₀ m ∈ G.X) (hs : ∀ ν, 2 * (m ν : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hs' : ∀ ν, 2 * (m ν : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    G.τ.map (CoreLean.pt x₀ m) = CoreLean.pt (G.τ.map x₀) m := by
  rw [pt_eq_ofs] at hm ⊢
  rw [pt_eq_ofs]
  exact G.map_ofs₁ hx₀ hm (fun i => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hs i)
    (fun i => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hs' i)

variable {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
  {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X) {K : ℕ}
  (hbox : ∀ m : Fin 4 → ℕ, (∀ ν, m ν ≤ K) → CoreLean.pt x₀ m ∈ G.X)
  (hK : 2 * (K : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hK' : 2 * (K : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (hU : ∀ y ∈ G.X, ∀ ν, U' ν (G.τ.map y) = U ν y)

include hx₀ hbox hK hK' hU in
/-- **The holonomies along the segments of the box agree.** -/
lemma lineProd_map (b : Fin 4 → ℕ) (hb : ∀ ν, b ν ≤ K) (μ : Fin 4) (k : ℕ) (hk : k ≤ K + 1) :
    lineProd U' (G.τ.map x₀) b μ k = lineProd U x₀ b μ k := by
  induction k with
  | zero => rw [lineProd_zero, lineProd_zero]
  | succ k ih =>
    rw [lineProd_succ, lineProd_succ, ih (by omega)]
    have hm : ∀ ν, Function.update b μ k ν ≤ K := fun ν => by
      by_cases h : ν = μ
      · subst h; rw [Function.update_self]; omega
      · rw [Function.update_of_ne h]; exact hb ν
    have hpt := hbox _ hm
    rw [← G.map_pt hx₀ hpt (fun ν => by have := hm ν; omega) (fun ν => by have := hm ν; omega),
      hU _ hpt μ]

include hx₀ hbox hK hK' hU in
/-- **The holonomies along the tree of the box agree.** -/
lemma treeHol_map (m : Fin 4 → ℕ) (hm : ∀ ν, m ν ≤ K) :
    treeHol U' (G.τ.map x₀) m = treeHol U x₀ m := by
  have h0 : ∀ ν, (![0, 0, 0, 0] : Fin 4 → ℕ) ν ≤ K := fun ν => by fin_cases ν <;> simp
  have h1 : ∀ ν, (![0, 0, 0, m 3] : Fin 4 → ℕ) ν ≤ K := fun ν => by fin_cases ν <;> simp [hm 3]
  have h2 : ∀ ν, (![0, 0, m 2, m 3] : Fin 4 → ℕ) ν ≤ K := fun ν => by fin_cases ν <;> simp [hm 2, hm 3]
  have h3 : ∀ ν, (![0, m 1, m 2, m 3] : Fin 4 → ℕ) ν ≤ K := fun ν => by fin_cases ν <;> simp [hm 1, hm 2, hm 3]
  unfold treeHol
  rw [G.lineProd_map hx₀ hbox hK hK' hU _ h0 3 _ (by have := hm 3; omega),
    G.lineProd_map hx₀ hbox hK hK' hU _ h1 2 _ (by have := hm 2; omega),
    G.lineProd_map hx₀ hbox hK hK' hU _ h2 1 _ (by have := hm 1; omega),
    G.lineProd_map hx₀ hbox hK hK' hU _ h3 0 _ (by have := hm 0; omega)]

include hx₀ hbox hK hK' hU in
/-- **The gauges of contours at a point of the box and at its image agree.** -/
lemma treeGauge_map (m : Fin 4 → ℕ) (hm : ∀ ν, m ν ≤ K) :
    treeGauge U' (G.τ.map x₀) (G.τ.map (CoreLean.pt x₀ m)) = treeGauge U x₀ (CoreLean.pt x₀ m) := by
  have hlt : ∀ μ, m μ < SequenceAverages.N0 G.T := fun μ => by have := hm μ; omega
  have hlt' : ∀ μ, m μ < SequenceAverages.N0 G.T' := fun μ => by have := hm μ; omega
  rw [G.map_pt hx₀ (hbox m hm) (fun ν => by have := hm ν; omega) (fun ν => by have := hm ν; omega),
    treeGauge_pt _ _ hlt', treeGauge_pt _ _ hlt, G.treeHol_map hx₀ hbox hK hK' hU m hm]

/-- **The gauges of contours of corresponding cubes agree at corresponding points of the box** of the side `K` from the
corner: `cubeU` is formed from the holonomies of the configuration from the corner (`treeGauge_map`), the corners and
the base sites correspond, and the configurations of the pairs agree at corresponding sites of `X`. -/
theorem cubeU_map [NeZero N] {n : ℕ} {k : Fin 4 → Fin (StepCubes.stepQ G.S n)}
    {k' : Fin 4 → Fin (StepCubes.stepQ G.S' n)}
    (q : RetainedSmallField.PairOn (N := N) G.S (RetainedSmallField.cube0 G.S n k))
    (q' : RetainedSmallField.PairOn (N := N) G.S' (RetainedSmallField.cube0 G.S' n k'))
    (hcX : RetainedSmallField.cubeCorner G.S n k ∈ G.X)
    (hcorner : G.τ.map (RetainedSmallField.cubeCorner G.S n k) = RetainedSmallField.cubeCorner G.S' n k')
    (hLL : G.S'.L ^ (G.S'.mM + n) = G.S.L ^ (G.S.mM + n)) {K : ℕ}
    (hbox : ∀ m : Fin 4 → ℕ, (∀ ν, m ν ≤ K) → CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m ∈ G.X)
    (hK : 2 * (K : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hK' : 2 * (K : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (h6 : 6 * G.S.L ^ (G.S.mM + n) ≤ K)
    (hU : ∀ y ∈ G.X, ∀ ν, RetainedSmallField.pairConfig G.S' q' ν (G.τ.map y) =
      RetainedSmallField.pairConfig G.S q ν y)
    (m : Fin 4 → ℕ) (hm : ∀ ν, m ν ≤ K) :
    RetainedSmallField.cubeU G.S' n k' q' (G.τ.map (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m)) =
      RetainedSmallField.cubeU G.S n k q (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m) := by
  have hb : ∀ ν, (fun _ : Fin 4 => 6 * G.S.L ^ (G.S.mM + n)) ν ≤ K := fun _ => h6
  have hbase : RetainedSmallField.baseSite G.S' n k' =
      G.τ.map (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) (fun _ => 6 * G.S.L ^ (G.S.mM + n))) := by
    rw [RetainedSmallField.baseSite_eq_pt, hLL, ← hcorner]
    exact (G.map_pt hcX (hbox _ hb) (fun ν => by have := hb ν; omega) (fun ν => by have := hb ν; omega)).symm
  have e1 := G.treeGauge_map hcX hbox hK hK' hU _ hb
  have e2 := G.treeGauge_map hcX hbox hK hK' hU m hm
  unfold RetainedSmallField.cubeU
  rw [hbase, ← hcorner, RetainedSmallField.baseSite_eq_pt G.S n k]
  exact congrArg₂ (fun a b => a⁻¹ * b) e1 e2

/-- **The gauge transforms of the configurations of corresponding pairs by their gauges of contours agree** at a bond of
the box from the corner. -/
theorem gauge_cubeU_map [NeZero N] {n : ℕ} {k : Fin 4 → Fin (StepCubes.stepQ G.S n)}
    {k' : Fin 4 → Fin (StepCubes.stepQ G.S' n)}
    (q : RetainedSmallField.PairOn (N := N) G.S (RetainedSmallField.cube0 G.S n k))
    (q' : RetainedSmallField.PairOn (N := N) G.S' (RetainedSmallField.cube0 G.S' n k'))
    (hcX : RetainedSmallField.cubeCorner G.S n k ∈ G.X)
    (hcorner : G.τ.map (RetainedSmallField.cubeCorner G.S n k) = RetainedSmallField.cubeCorner G.S' n k')
    (hLL : G.S'.L ^ (G.S'.mM + n) = G.S.L ^ (G.S.mM + n)) {K : ℕ}
    (hbox : ∀ m : Fin 4 → ℕ, (∀ ν, m ν ≤ K) → CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m ∈ G.X)
    (hK : 2 * (K : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hK' : 2 * (K : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (h6 : 6 * G.S.L ^ (G.S.mM + n) ≤ K)
    (hU : ∀ y ∈ G.X, ∀ ν, RetainedSmallField.pairConfig G.S' q' ν (G.τ.map y) =
      RetainedSmallField.pairConfig G.S q ν y)
    (m : Fin 4 → ℕ) (μ : Fin 4) (hm : ∀ ν, m ν ≤ K) (hmμ : m μ + 1 ≤ K) :
    (RetainedSmallField.pairConfig G.S' q').gauge (RetainedSmallField.cubeU G.S' n k' q') μ
        (G.τ.map (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m)) =
      (RetainedSmallField.pairConfig G.S q).gauge (RetainedSmallField.cubeU G.S n k q) μ
        (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m) := by
  have hm₂ : ∀ ν, Function.update m μ (m μ + 1) ν ≤ K := fun ν => by
    by_cases h : ν = μ
    · subst h; rw [Function.update_self]; exact hmμ
    · rw [Function.update_of_ne h]; exact hm ν
  have e1 : G.τ.map (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m) +
        CoreLean.unit (SequenceAverages.N0 G.T') μ =
      G.τ.map (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) (Function.update m μ (m μ + 1))) := by
    rw [G.map_pt hcX (hbox m hm) (fun ν => by have := hm ν; omega) (fun ν => by have := hm ν; omega),
      G.map_pt hcX (hbox _ hm₂) (fun ν => by have := hm₂ ν; omega) (fun ν => by have := hm₂ ν; omega),
      pt_add_unit]
  have a1 := G.cubeU_map q q' hcX hcorner hLL hbox hK hK' h6 hU m hm
  have a2 := G.cubeU_map q q' hcX hcorner hLL hbox hK hK' h6 hU _ hm₂
  have a3 := hU _ (hbox m hm) μ
  show RetainedSmallField.cubeU G.S' n k' q' (G.τ.map (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m)) *
      RetainedSmallField.pairConfig G.S' q' μ (G.τ.map (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m)) *
      (RetainedSmallField.cubeU G.S' n k' q' (G.τ.map (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m) +
        CoreLean.unit (SequenceAverages.N0 G.T') μ))⁻¹ =
    RetainedSmallField.cubeU G.S n k q (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m) *
      RetainedSmallField.pairConfig G.S q μ (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m) *
      (RetainedSmallField.cubeU G.S n k q (CoreLean.pt (RetainedSmallField.cubeCorner G.S n k) m +
        CoreLean.unit (SequenceAverages.N0 G.S) μ))⁻¹
  rw [e1, pt_add_unit, a1, a2]
  exact congrArg (fun g => _ * g * _) a3

end WGrid
end GridMaps
end CoreLean

end
