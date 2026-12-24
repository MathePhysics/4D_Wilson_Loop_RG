module

public import CoreLean.CubeIdentityAssembly

@[expose] public section

/-! # `prop:cube-gauge`, CG7a: the covariance of the gauge of contours

Proof of `prop:cube-gauge`, "The covariance (iii)": "Let `𝐔` and `𝐔' ≔ 𝐔^k` be representatives, `c ≔ k(x_□)` [...]. Then
`u'(z) = 𝐔'(τ_z) = c u(z) k(z)^{−1}`". The transport along a line of the tree of a transformed configuration is the
transport of the configuration conjugated by the values of `k` at the two ends (`lineProd_gauge`, by induction along the
line), and so is the transport along the tree (`treeHol_gauge`, the four lines meeting at their ends), and the tree gauge
(`treeGauge_gauge`). The transports along the tree from the corner `x₀` to the points of the box of `□₀` read only the
bonds of the box (`lineProd_congr`, `treeHol_congr`). Hence, for the pair `q^k`, whose bonds on `□₀` are those of
`(𝐔(q))^k`, the gauge of contours from `x_□` is `u_{q^k}(z) = k(x_□)u_q(z)k(z)^{−1}` at the sites `z` of `□₀`
(`cubeU_gaugePair`).
* `lineProd_gauge`, `treeHol_gauge`, `treeGauge_gauge`, `lineProd_congr`, `treeHol_congr`, `cubeU_gaugePair`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

section Tree

variable {n : ℕ} [NeZero n]

/-- **The transport along a line of a transformed configuration.** -/
theorem lineProd_gauge (V : Config N n) (u : Site n → GLN) (x₀ : Site n) (b : Fin 4 → ℕ) (μ : Fin 4) (k : ℕ) :
    lineProd (V.gauge u) x₀ b μ k =
      u (pt x₀ (Function.update b μ 0)) * lineProd V x₀ b μ k * (u (pt x₀ (Function.update b μ k)))⁻¹ := by
  induction k with
  | zero => simp [lineProd_zero]
  | succ k ih =>
    rw [lineProd_succ, lineProd_succ, ih]
    have e : pt x₀ (Function.update b μ k) + unit n μ = pt x₀ (Function.update b μ (k + 1)) := by
      rw [pt_add_unit]
      congr 1
      rw [Function.update_idem, Function.update_self]
    simp only [Config.gauge, e]
    group

/-- **The transport along the tree of a transformed configuration.** -/
theorem treeHol_gauge (V : Config N n) (u : Site n → GLN) (x₀ : Site n) (m : Fin 4 → ℕ) :
    treeHol (V.gauge u) x₀ m = u x₀ * treeHol V x₀ m * (u (pt x₀ m))⁻¹ := by
  unfold treeHol
  rw [lineProd_gauge, lineProd_gauge, lineProd_gauge, lineProd_gauge]
  have e0 : pt x₀ (Function.update ![0, 0, 0, 0] 3 0) = x₀ := by
    funext ν; fin_cases ν <;> simp [pt, Function.update]
  have e1 : pt x₀ (Function.update ![0, 0, 0, 0] 3 (m 3)) = pt x₀ (Function.update ![0, 0, 0, m 3] 2 0) := by
    congr 1; funext ν; fin_cases ν <;> simp [Function.update]
  have e2 : pt x₀ (Function.update ![0, 0, 0, m 3] 2 (m 2)) = pt x₀ (Function.update ![0, 0, m 2, m 3] 1 0) := by
    congr 1; funext ν; fin_cases ν <;> simp [Function.update]
  have e3 : pt x₀ (Function.update ![0, 0, m 2, m 3] 1 (m 1)) = pt x₀ (Function.update ![0, m 1, m 2, m 3] 0 0) := by
    congr 1; funext ν; fin_cases ν <;> simp [Function.update]
  have e4 : pt x₀ (Function.update ![0, m 1, m 2, m 3] 0 (m 0)) = pt x₀ m := by
    congr 1; funext ν; fin_cases ν <;> simp [Function.update]
  rw [e0, e1, e2, e3, e4]
  group

/-- **The tree gauge of a transformed configuration.** -/
theorem treeGauge_gauge (V : Config N n) (u : Site n → GLN) (x₀ x : Site n) :
    treeGauge (V.gauge u) x₀ x = u x₀ * treeGauge V x₀ x * (u x)⁻¹ := by
  unfold treeGauge
  rw [treeHol_gauge]
  congr 3
  funext ν
  simp [pt, ZMod.natCast_zmod_val]

/-- The transport along a line reads only the bonds of the line. -/
theorem lineProd_congr {V V' : Config N n} (x₀ : Site n) (b : Fin 4 → ℕ) (μ : Fin 4) (k : ℕ)
    (h : ∀ i, i < k → V μ (pt x₀ (Function.update b μ i)) = V' μ (pt x₀ (Function.update b μ i))) :
    lineProd V x₀ b μ k = lineProd V' x₀ b μ k := by
  induction k with
  | zero => rw [lineProd_zero, lineProd_zero]
  | succ k ih =>
    rw [lineProd_succ, lineProd_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

/-- **The transport along the tree to a point of a box reads only the bonds of the box.** -/
theorem treeHol_congr {V V' : Config N n} (x₀ : Site n) {ℓv : Fin 4 → ℕ} {m : Fin 4 → ℕ} (hm : InBox ℓv m)
    (h : ∀ (m' : Fin 4 → ℕ) (μ : Fin 4), InBox ℓv m' → m' μ + 1 < ℓv μ → V μ (pt x₀ m') = V' μ (pt x₀ m')) :
    treeHol V x₀ m = treeHol V' x₀ m := by
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
  unfold treeHol
  rw [lineProd_congr x₀ _ 3 _ (fun i hi => h _ _ (fun κ => by fin_cases κ <;> simp [Function.update] <;> omega)
      (by simp [Function.update]; omega)),
    lineProd_congr x₀ _ 2 _ (fun i hi => h _ _ (fun κ => by fin_cases κ <;> simp [Function.update] <;> omega)
      (by simp [Function.update]; omega)),
    lineProd_congr x₀ _ 1 _ (fun i hi => h _ _ (fun κ => by fin_cases κ <;> simp [Function.update] <;> omega)
      (by simp [Function.update]; omega)),
    lineProd_congr x₀ _ 0 _ (fun i hi => h _ _ (fun κ => by fin_cases κ <;> simp [Function.update] <;> omega)
      (by simp [Function.update]; omega))]

end Tree

section Cube

variable [NeZero N] {S : SeqDom}

/-- **The gauge of contours of `q^k` on `□₀`**: `u_{q^k}(z) = k(x_□)u_q(z)k(z)^{−1}`. -/
theorem cubeU_gaugePair {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k)) (u : Site (SequenceAverages.N0 S) → GLN)
    {z : Site (SequenceAverages.N0 S)} (hz : z ∈ fineSet S (cube0 S n k)) :
    cubeU S n k (gaugePair S u q) z = u (baseSite S n k) * cubeU S n k q z * (u z)⁻¹ := by
  -- the configurations agree on the bonds of `□₀`
  have hagree : ∀ (m' : Fin 4 → ℕ) (μ : Fin 4), InBox (fun _ => 2 * (6 * S.L ^ (S.mM + n))) m' →
      m' μ + 1 < 2 * (6 * S.L ^ (S.mM + n)) →
      pairConfig S (gaugePair S u q) μ (pt (cubeCorner S n k) m') =
        (pairConfig S q).gauge u μ (pt (cubeCorner S n k) m') := fun m' μ hm' hμ => by
    have hb : pt (cubeCorner S n k) m' ∈ bondsOf (fineSet S (cube0 S n k)) μ := by
      refine ⟨pt_mem_cube0 hn h10 k hm', ?_⟩
      rw [pt_add_unit]
      exact pt_mem_cube0 hn h10 k (inBox_succ hm' hμ)
    exact support_config_value_on S (fineSet S (cube0 S n k)) ((pairConfig S q).gauge u) μ _ hb
  have htg : ∀ y ∈ fineSet S (cube0 S n k),
      treeGauge (pairConfig S (gaugePair S u q)) (cubeCorner S n k) y =
        u (cubeCorner S n k) * treeGauge (pairConfig S q) (cubeCorner S n k) y * (u y)⁻¹ := fun y hy => by
    obtain ⟨hbox, hpt⟩ := site_cube0_box hn h10 k hy
    rw [← treeGauge_gauge]
    unfold treeGauge
    exact treeHol_congr _ hbox hagree
  have hxb : baseSite S n k ∈ fineSet S (cube0 S n k) := by
    rw [baseSite_eq_pt S n k]
    exact pt_mem_cube0 hn h10 k (fun _ => by
      show 6 * S.L ^ (S.mM + n) < 2 * (6 * S.L ^ (S.mM + n))
      have := Nat.one_le_pow (S.mM + n) S.L S.Lpos; omega)
  unfold cubeU
  rw [htg _ hxb, htg _ hz]
  group

end Cube

end RetainedSmallField
end CoreLean

end
