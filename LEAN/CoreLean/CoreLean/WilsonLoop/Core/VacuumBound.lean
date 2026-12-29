module

public import CoreLean.ClusterMarked
public import CoreLean.WilsonLoop.Core.LinearSize

/-!
# Small activities and the clusters which meet a union of cubes — `lem:fluctuation-kp`

Bounds of the activities of the polymers of a grid of cubes in the linear size of the Core, and
what they give for the clusters of these polymers (`Continuum Limit Drafts/BALABAN_CORE.tex`).
Under the vacuum bound `eq:vacuum-activity-bound`, `|H(Z)| ≤ e^{-5κ} e^{-κ d(Z)}` with
`κ ≥ κ_vac`, the series `Σ_{𝒞 ≁ M} φ^T(𝒞)` over the clusters incompatible with a union `M` of
cubes converges absolutely, with `Σ_{𝒞 ≁ M} |φ^T(𝒞)| ≤ c #(M)` (`lem:fluctuation-kp`(ii)); the
series `Ψ(M)` and `Ψ_≥(T)` of `lem:marked-expansion` converge absolutely and are bounded by
`c #(M)`, `M ∈ T`; and `Ξ(𝔐) / Ξ(∅) = Q(𝔐) Π_{M ∈ 𝔐} e^{-Ψ(M)}`.

Upstream proves `lem:fluctuation-kp` and the ratio in its linear size `CoreLean.size`
(`CoreLean.PolymerGrid.fluctuation_kp_ii`, `CoreLean.PolymerGrid.marked_ratio`,
`CoreLean.PolymerGrid.marked_expansion`); on the polymers, which are connected, it is the linear
size `CubeGrid.linSize` of the Core (`CubeGrid.linSize_eq_size`).

## Main definitions

* `CubeGrid.IsActivityBounded g ε κ H`: `|H(Z)| ≤ ε e^{-κ d(Z)}`, the form of the hypotheses of
  `thm:polymer-logarithm` and of `eq:vacuum-activity-bound`.
* `CubeGrid.IsVacuumBounded g κ H`: `eq:vacuum-activity-bound`, the case `ε = e^{-5κ}`.

## Main statements

* `CubeGrid.IsActivityBounded.mono`, `CubeGrid.isVacuumBounded_of_norm_le`: the bound passes to
  larger `ε` and smaller `κ` (the proof of `cor:step-kp`).
* `CubeGrid.IsVacuumBounded.summable_norm_phiT`, `.tsum_norm_phiT_le`: **the absolute
  convergence of `Σ_{𝒞 ≁ M} φ^T(𝒞)`** over the individual clusters, and the bound `c #(M)`.
* `CubeGrid.IsVacuumBounded.tsum_clTerm_eq_tsum_phiT`: a series of upstream's form
  (`Ψ(M)`, `Ψ_≥(T)`) is the sum of `φ^T(𝒞)` over the clusters with the property.
* `.summable_norm_psi`, `.summable_norm_psiGe`, `.norm_psi_le`, `.norm_psiGe_le`: `Ψ(M)` and
  `Ψ_≥(T)` converge absolutely, `|Ψ(M)| ≤ c #(M)` and `|Ψ_≥(T)| ≤ c #(M)` for `M ∈ T`.
* `.xim_empty_ne_zero`, `.xim_div_xim_empty`, `.inv_xim_empty_smul_sum`: `Ξ(∅) ≠ 0`,
  `Ξ(𝔐) / Ξ(∅) = Q(𝔐) Π_M e^{-Ψ(M)}`, and the last step of the proof of `lem:marked-expansion`.
* `PolymerGrid.qm_empty`: `Q(∅) = 1`.

## Implementation notes

* **Clusters** are upstream's: a cluster of `k + 1` polymers of `P` is a sequence
  `Fin (k + 1) → P`, with the weight `φ^T(𝒞) = (1/(k+1)!) ρ^T(𝒞) Π_j H(Z_j)`
  (`CoreLean.PolymerGrid.phiT`); the set of all clusters is the sigma type
  `Σ k, Fin (k + 1) → P`.  Upstream's series `Ψ(M)`, `Ψ_≥(T)` sum over `k` the finite sums
  `CoreLean.PolymerGrid.clTerm` of the clusters of `k + 1` polymers; their absolute convergence over
  the individual clusters is `summable_norm_phiT`.
* **`Ψ_≥(∅)`** is the sum over all clusters; every cluster is incompatible with the union of all
  cubes, so the bounds hold with `c #(univ)`.
* **The existing hypotheses** `∀ Z, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z)` of
  `CubeGrid.polymer_logarithm` and `Core/PolymerGas.lean` are `IsActivityBounded` unfolded.

## References

* Core, `eq:vacuum-activity-bound`, `lem:fluctuation-kp`, `lem:marked-expansion` and its proof,
  `cor:step-kp`, `thm:polymer-logarithm`; [WL]
  (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `prop:marked-polymers`
  (`|Ψ(M)| ≤ c #(M)`).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-! ### Activities bounded in the linear size -/

/-- **Activities bounded in the linear size** (Core, the hypothesis of `thm:polymer-logarithm`;
with `ε = e^{-5κ}`, `eq:vacuum-activity-bound`): the activities `H` of a set `P` of unions of
cubes of the grid `g` satisfy `|H(Z)| ≤ ε e^{-κ d(Z)}`, `d` the linear size of the grid. -/
def IsActivityBounded (ε κ : ℝ) {P : Finset (Finset g.Idx)} (H : P → ℂ) : Prop :=
  ∀ Z, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)

/-- **The vacuum bound** (Core, `eq:vacuum-activity-bound`, the hypothesis of
`lem:fluctuation-kp` and `lem:marked-expansion`): `|H(Z)| ≤ e^{-5κ} e^{-κ d(Z)}`. -/
abbrev IsVacuumBounded (κ : ℝ) {P : Finset (Finset g.Idx)} (H : P → ℂ) : Prop :=
  g.IsActivityBounded (Real.exp (-5 * κ)) κ H

variable {g} {P : Finset (Finset g.Idx)} {H : P → ℂ} {ε κ : ℝ}

namespace IsActivityBounded

/-- The bound passes to a larger factor `ε'` and a smaller rate `κ'`. -/
theorem mono {ε' κ' : ℝ} (h : g.IsActivityBounded ε κ H) (hε : ε ≤ ε') (hκ : κ' ≤ κ) :
    g.IsActivityBounded ε' κ' H := fun Z ↦ by
  have hd := linSize_nonneg Z.1
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h Z)) (Real.exp_pos _)
  exact (h Z).trans (mul_le_mul hε (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (hε0.trans hε))

/-- The bound in upstream's linear size `CoreLean.size` on connected unions
(`CubeGrid.linSize_eq_size`), the form of the hypotheses of upstream's cluster expansion. -/
theorem norm_le_size (h : g.IsActivityBounded ε κ H) (hP : ∀ Z ∈ P, Cubes.IsConn Z) (Z : P) :
    ‖H Z‖ ≤ ε * Real.exp (-κ * size g.side g.num Z.1) := by
  rw [← linSize_eq_size g (hP _ Z.2)]
  exact h Z

end IsActivityBounded

/-- **A bound with a higher rate gives the vacuum bound** (Core, the proof of `cor:step-kp`):
`|H(Z)| ≤ ε e^{-κ' d(Z)}` with `ε ≤ e^{-5κ}` and `κ ≤ κ'` gives `eq:vacuum-activity-bound` with
the rate `κ`.  Upstream's `CoreLean.StepKP.kp_bound` is the scalar case `κ' = (1 + δ_L) κ`, and
`CoreLean.StepKP.kappa_vac_le` gives `κ ≥ κ_vac` from `κ ≥ 10 κ₂`. -/
theorem isVacuumBounded_of_norm_le {κ' : ℝ} (hH : g.IsActivityBounded ε κ' H)
    (hε : ε ≤ Real.exp (-5 * κ)) (hκ : κ ≤ κ') : g.IsVacuumBounded κ H :=
  hH.mono hε hκ

/-! ### The clusters which meet a union of cubes -/

namespace IsVacuumBounded

omit [NeZero n] in
/-- The sum of `|φ^T(𝒞)|` over the clusters of `k + 1` polymers with a property which implies
`𝒞 ≁ M` is at most the term of `lem:fluctuation-kp`(ii) (the weight `2^{9 #(𝒞)} ≥ 1`). -/
private theorem sum_norm_phiT_le_kpTerm (pred : (k : ℕ) → (Fin (k + 1) → P) → Prop)
    [∀ k Z, Decidable (pred k Z)] (M : Finset g.Idx)
    (hpred : ∀ k Z, pred k Z → ∃ i, NotSim (Z i).1 M) (k : ℕ) :
    ∑ Z : Fin (k + 1) → P, ‖if pred k Z then phiT P H Z else 0‖ ≤ kpTerm P H M 0 k := by
  classical
  unfold kpTerm
  refine sum_le_sum fun Z _ ↦ ?_
  by_cases hZ : pred k Z
  · simp only [hZ, hpred k Z hZ, ite_true, zero_mul, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num))
  · simp only [hZ, ite_false, norm_zero]
    split_ifs <;> positivity

/-- Every polymer is incompatible with the union of all cubes. -/
private theorem notSim_univ (hP : ∀ Z ∈ P, Cubes.IsConn Z) (Z : P) :
    NotSim Z.1 (univ : Finset g.Idx) := by
  obtain ⟨x, hx⟩ := (hP _ Z.2).nonempty
  exact ⟨x, hx, x, mem_univ x, Or.inl rfl⟩

variable (h : g.IsVacuumBounded κ H) (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hκ : kappaVac ≤ κ)
include h hP hκ

/-- Upstream's `marked_ratio` for vacuum-bounded activities. -/
private theorem markedRatio (𝔐 : Finset (Finset g.Idx)) :
    Xim P H ∅ ≠ 0 ∧ Xim P H 𝔐 / Xim P H ∅ = Qm P H 𝔐 * ∏ M ∈ 𝔐, Complex.exp (-Psi P H M) :=
  have r := marked_ratio (Nat.cast_pos.2 g.side_pos) P hP hκ H (h.norm_le_size hP) 𝔐
  ⟨r.1, r.2.2.2⟩

/-- **`Σ_{𝒞 ≁ M} φ^T(𝒞)` converges absolutely** (Core, `lem:fluctuation-kp`(ii), and the
absolute convergence of `lem:marked-expansion`): for vacuum-bounded activities with
`κ ≥ κ_vac`, the series of `φ^T(𝒞)` over the individual clusters `𝒞` with a property which
implies `𝒞 ≁ M` converges absolutely. -/
theorem summable_norm_phiT (pred : (k : ℕ) → (Fin (k + 1) → P) → Prop)
    [∀ k Z, Decidable (pred k Z)] (M : Finset g.Idx)
    (hpred : ∀ k Z, pred k Z → ∃ i, NotSim (Z i).1 M) :
    Summable fun 𝒞 : (Σ k, Fin (k + 1) → P) ↦ ‖if pred 𝒞.1 𝒞.2 then phiT P H 𝒞.2 else 0‖ := by
  have hκ0 : 2 ^ 9 * (1 + 0 + 16 * Real.log 2) ≤ κ := by unfold kappaVac at hκ; linarith
  obtain ⟨hs, -⟩ :=
    fluctuation_kp_ii (Nat.cast_pos.2 g.side_pos) P hP le_rfl hκ0 H (h.norm_le_size hP) M
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun _ ↦ .of_finite, ?_⟩
  simp_rw [tsum_fintype]
  exact .of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    (sum_norm_phiT_le_kpTerm (H := H) pred M hpred) hs

/-- **`Σ_{𝒞 ≁ M} |φ^T(𝒞)| ≤ c #(M)`** (Core, `lem:fluctuation-kp`(ii), with the weight
`2^{9 #(𝒞)} ≥ 1` dropped), `c = (9/64) e^{-4κ}` (`CoreLean.PolymerGrid.cKP`), the sum over the
clusters with a property which implies `𝒞 ≁ M`. -/
theorem tsum_norm_phiT_le (pred : (k : ℕ) → (Fin (k + 1) → P) → Prop)
    [∀ k Z, Decidable (pred k Z)] (M : Finset g.Idx)
    (hpred : ∀ k Z, pred k Z → ∃ i, NotSim (Z i).1 M) :
    ∑' 𝒞 : (Σ k, Fin (k + 1) → P), ‖if pred 𝒞.1 𝒞.2 then phiT P H 𝒞.2 else 0‖ ≤
      cKP κ * M.card := by
  have hκ0 : 2 ^ 9 * (1 + 0 + 16 * Real.log 2) ≤ κ := by unfold kappaVac at hκ; linarith
  obtain ⟨hs, hle⟩ :=
    fluctuation_kp_ii (Nat.cast_pos.2 g.side_pos) P hP le_rfl hκ0 H (h.norm_le_size hP) M
  have hsum := h.summable_norm_phiT hP hκ pred M hpred
  rw [hsum.tsum_sigma' fun _ ↦ .of_finite]
  simp_rw [tsum_fintype]
  have hb := sum_norm_phiT_le_kpTerm (H := H) pred M hpred
  exact (Summable.tsum_le_tsum hb (.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    hb hs) hs).trans hle

/-- **A series of upstream's form is the sum over the clusters** (Core, the definitions of `Ψ(M)`
and `Ψ_≥(T)` in `lem:marked-expansion`): the series over `k` of the sums
`CoreLean.PolymerGrid.clTerm` over the clusters of `k + 1` polymers with a property which implies
`𝒞 ≁ M` is the (absolutely convergent) sum of `φ^T(𝒞)` over the individual clusters with it. -/
theorem tsum_clTerm_eq_tsum_phiT (pred : (k : ℕ) → (Fin (k + 1) → P) → Prop) (M : Finset g.Idx)
    (hpred : ∀ k Z, pred k Z → ∃ i, NotSim (Z i).1 M) :
    ∑' k, clTerm P H pred k =
      ∑' 𝒞 : (Σ k, Fin (k + 1) → P), open scoped Classical in
        if pred 𝒞.1 𝒞.2 then phiT P H 𝒞.2 else 0 := by
  classical
  rw [((h.summable_norm_phiT hP hκ pred M hpred).of_norm).tsum_sigma' fun _ ↦ .of_finite]
  simp_rw [tsum_fintype]
  rfl

/-- **`Σ_{k} |Σ_{𝒞 of k + 1 polymers} φ^T(𝒞)|` converges** for a property which implies
`𝒞 ≁ M`, the per-size form of `summable_norm_phiT`. -/
theorem summable_norm_clTerm (pred : (k : ℕ) → (Fin (k + 1) → P) → Prop) (M : Finset g.Idx)
    (hpred : ∀ k Z, pred k Z → ∃ i, NotSim (Z i).1 M) :
    Summable fun k ↦ ‖clTerm P H pred k‖ := by
  classical
  have hs := (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).1
    (h.summable_norm_phiT hP hκ pred M hpred) |>.2
  simp_rw [tsum_fintype] at hs
  exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sum_le _ _) hs

/-- **The norm of a series of upstream's form is at most `c #(M)`** for a property which implies
`𝒞 ≁ M`: `|Σ_𝒞 φ^T(𝒞)| ≤ Σ_𝒞 |φ^T(𝒞)| ≤ c #(M)` (`tsum_clTerm_eq_tsum_phiT`,
`tsum_norm_phiT_le`). -/
theorem norm_tsum_clTerm_le (pred : (k : ℕ) → (Fin (k + 1) → P) → Prop) (M : Finset g.Idx)
    (hpred : ∀ k Z, pred k Z → ∃ i, NotSim (Z i).1 M) :
    ‖∑' k, clTerm P H pred k‖ ≤ cKP κ * M.card := by
  classical
  rw [h.tsum_clTerm_eq_tsum_phiT hP hκ pred M hpred]
  exact (norm_tsum_le_tsum_norm (h.summable_norm_phiT hP hκ pred M hpred)).trans
    (h.tsum_norm_phiT_le hP hκ pred M hpred)

/-- **`Ψ(M)` converges absolutely** (Core, `lem:marked-expansion`, from `lem:fluctuation-kp`(ii)):
the series over `k` of the sums of `φ^T(𝒞)` over the clusters of `k + 1` polymers incompatible
with `M`; over the individual clusters, `summable_norm_phiT`. -/
theorem summable_norm_psi (M : Finset g.Idx) :
    Summable fun k ↦ ‖clTerm P H (fun _ Z ↦ ∃ i, NotSim (Z i).1 M) k‖ :=
  h.summable_norm_clTerm hP hκ _ M fun _ _ h ↦ h

/-- **`Ψ_≥(T)` converges absolutely** (Core, `lem:marked-expansion`, from `lem:fluctuation-kp`(ii)):
the series over `k` of the sums of `φ^T(𝒞)` over the clusters of `k + 1` polymers incompatible
with every member of `T`; for `T = ∅`, all clusters, which are incompatible with the union of all
cubes. -/
theorem summable_norm_psiGe (T : Finset (Finset g.Idx)) :
    Summable fun k ↦ ‖clTerm P H (fun _ Z ↦ ∀ M ∈ T, ∃ i, NotSim (Z i).1 M) k‖ := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨M, hM⟩
  · exact h.summable_norm_clTerm hP hκ _ univ fun _ Z _ ↦ ⟨0, notSim_univ hP (Z 0)⟩
  · exact h.summable_norm_clTerm hP hκ _ M fun _ _ h ↦ h M hM

/-- **`|Ψ(M)| ≤ c #(M)`** (Core, `lem:fluctuation-kp`(ii); [WL], `prop:marked-polymers`(ii)), with
`c = (9/64) e^{-4κ}` (`CoreLean.PolymerGrid.cKP`). -/
theorem norm_psi_le (M : Finset g.Idx) : ‖Psi P H M‖ ≤ cKP κ * M.card :=
  h.norm_tsum_clTerm_le hP hκ _ M fun _ _ h ↦ h

/-- **`|Ψ_≥(T)| ≤ c #(M)` for every `M ∈ T`** (Core, `lem:fluctuation-kp`(ii), the clusters of
`Ψ_≥(T)` being incompatible with `M`). -/
theorem norm_psiGe_le {T : Finset (Finset g.Idx)} {M : Finset g.Idx} (hM : M ∈ T) :
    ‖PsiGe P H T‖ ≤ cKP κ * M.card :=
  h.norm_tsum_clTerm_le hP hκ _ M fun _ _ h ↦ h M hM

/-! ### The ratio of the polymer sums -/

/-- **`Ξ(∅) ≠ 0`** (Core, `lem:marked-expansion`, from `lem:fluctuation-kp`(iii)): the polymer sum
of vacuum-bounded activities with `κ ≥ κ_vac` does not vanish. -/
theorem xim_empty_ne_zero : Xim P H ∅ ≠ 0 :=
  (h.markedRatio hP hκ ∅).1

/-- **`Ξ(𝔐) / Ξ(∅) = Q(𝔐) Π_{M ∈ 𝔐} e^{-Ψ(M)}`** (Core, the proof of `lem:marked-expansion`), for
polymers with vacuum-bounded activities, `κ ≥ κ_vac`, and any finite family `𝔐` of unions of
cubes (upstream's `CoreLean.PolymerGrid.marked_ratio`). -/
theorem xim_div_xim_empty (𝔐 : Finset (Finset g.Idx)) :
    Xim P H 𝔐 / Xim P H ∅ = Qm P H 𝔐 * ∏ M ∈ 𝔐, Complex.exp (-Psi P H M) :=
  (h.markedRatio hP hκ 𝔐).2

/-- **`Ξ(∅)⁻¹ Σ_𝔐 Ξ(𝔐) c(𝔐) = Σ_𝔐 Q(𝔐) Π_M e^{-Ψ(M)} c(𝔐)`** (Core, the last step of the proof
of `lem:marked-expansion`), for polymers with vacuum-bounded activities, `κ ≥ κ_vac`, any finite
set `F` of families of unions of cubes and any terms `c(𝔐)` in a complex vector space
(upstream's `CoreLean.PolymerGrid.marked_expansion`). -/
theorem inv_xim_empty_smul_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : Finset (Finset (Finset g.Idx))) (c : Finset (Finset g.Idx) → V) :
    (Xim P H ∅)⁻¹ • ∑ 𝔐 ∈ F, Xim P H 𝔐 • c 𝔐 =
      ∑ 𝔐 ∈ F, (Qm P H 𝔐 * ∏ M ∈ 𝔐, Complex.exp (-Psi P H M)) • c 𝔐 :=
  marked_expansion (Nat.cast_pos.2 g.side_pos) P hP hκ H (h.norm_le_size hP) F c

end IsVacuumBounded

end CubeGrid

/-- **`Q(∅) = 1`** (Core, `lem:marked-expansion`): the empty family has no subfamily `T` with
`#T ≥ 2`, so the exponent of upstream's `CoreLean.PolymerGrid.Qm` is the empty sum. -/
@[simp]
theorem PolymerGrid.qm_empty {N : ℕ} (P : Finset (Finset (Fin 4 → ZMod N))) (H : P → ℂ) :
    Qm P H ∅ = 1 := by
  simp [Qm, filter_singleton]

end CoreLean.WilsonLoop
