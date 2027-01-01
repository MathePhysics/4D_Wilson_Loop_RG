module

public import CoreLean.WilsonLoop.Core.StraightLiftConfig
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.WilsonLoop.Core.FinerGauge

/-!
# Locality of the map of the sources of two runs

The map `Π(K, ψ, p) = (Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)` of Supplement `eq:divergence-source-map` reads a
source of run B at a site of run A only within `5a₀` of the site.  The current
`f_𝔰 = D^*K + Dψ + p` reads a source at a bond only within one lattice step of its first end.

## Main statements

* `MultiscaleAverages.Q2step_apply_congr`, `MultiscaleAverages.QpStep_apply_congr`: the averages of
  `2`-forms and of `0`-forms read their argument on a box.
* `MultiscaleAverages.firstFormLiftT_eq`, `MultiscaleAverages.firstFormLiftT_apply_cast`: the
  transposed lift between the finest lattices of the two runs is `straightLiftT`.
* `SeqDom.IsLocalShift.sourceMap_congr`: the locality of `Π`.
* `WalkLocal.retainedTripleSource_congr`, `WalkLocal.retainedTripleCompress_congr`: the locality of
  the current of a source and of the compression to a set.

## Implementation notes

The widest reading of `Π` is that of the transposed lift, `9h + 3 < 5L` steps of the lattice of
run B, with `L = 2h + 1` and `a₀ = L a_{-1}`.

## References

* Supplement `eq:divergence-source-map`, `lem:curl-average`, `lem:form-lift`(ii), (iv),
  `lem:two-run-parameter-operators`.
* Core `def:operator-triple`, `def:divergence-kinds`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open ConcretePairing Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages
  LatticePaths RelativeAverage AverageHolo Blocks WilsonLoop

variable {N : ℕ}

/-! ### The averages and the transposed lift -/

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **The block average of a `0`-form reads the form on the block** (Core `eq:block-average`). -/
theorem QpStep_apply_congr (V : Config N (nn h m k j)) {l l' : Form0 N (nn h m k j)}
    {y : Site (nn h m k (j + 1))}
    (hl : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ h) →
      l (ofs (up h m k j y) w) = l' (ofs (up h m k j y) w)) :
    QpStep h m k j V l y = QpStep h m k j V l' y := by
  rw [QpStep_apply, QpStep_apply, blockAvg, blockAvg]
  exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ by rw [hl _ (GridMaps.abs_offP_le h x)])

/-- **The average of a `2`-form reads the form on a box** (Supplement `lem:curl-average`): the
plaquettes of the translates of the coarse plaquette begin within `5h` of its first corner. -/
theorem Q2step_apply_congr (V : Config N (nn h m k j)) {F F' : Form2 N (nn h m k j)} {μ ν : Fin 4}
    {y : Site (nn h m k (j + 1))}
    (hF : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 5 * h) →
      F μ ν (ofs (up h m k j y) w) = F' μ ν (ofs (up h m k j y) w)) :
    Q2step h m k j V F μ ν y = Q2step h m k j V F' μ ν y := by
  rw [Q2step_apply, Q2step_apply, meanTransport, meanTransport]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s hs ↦
    Finset.sum_congr rfl fun t ht ↦ ?_))
  rw [ofs_add_nsmul, ofs_add_nsmul, hF]
  intro i
  have hx := abs_le.1 (GridMaps.abs_offP_le h x i)
  have hs := Finset.mem_range.1 hs
  have ht := Finset.mem_range.1 ht
  simp only [Pi.add_apply, Pi.single_apply]
  rw [abs_le]
  split_ifs <;> omega

/-- `𝓛ᵀ` between the finest lattices of the two runs is the transposed torus lift (Supplement
`lem:form-lift`(iv)). -/
theorem firstFormLiftT_eq (U : Config N (nn h m (k + 1) 0)) (p : Form1 N (nn h m (k + 1) 0)) :
    firstFormLiftT U p =
      Form1.castₗ (nn_succ_succ h m k 0) (straightLiftT U (Nat.succ_pos k) ⊤ p) := by
  refine sub_eq_zero.1 ((pairForm1_nondegenerate (by positivity : (0 : ℝ) < (2 * h + 1 : ℕ))).1 _
    fun B ↦ ?_)
  obtain ⟨B, rfl⟩ := (Form1.castₗ (nn_succ_succ h m k 0)).surjective B
  rw [map_sub, LinearMap.sub_apply, firstFormLiftT, transpose_spec, sub_eq_zero]
  have e := pairForm1_straightLiftT (V := U) (Nat.succ_pos k) ⊤ 1 p B
  rw [one_mul] at e
  refine Eq.trans ?_ (e.symm.trans ?_)
  · simp [firstFormLift]
  · exact (pairForm1_cast_cast (nn_succ_succ h m k 0) _ (straightLiftT U _ ⊤ p) B).symm

/-- `𝓛ᵀ` at a site of run A is the transposed lift of one step at the corresponding site (Supplement
`lem:form-lift`(iv)). -/
theorem firstFormLiftT_apply_cast (U : Config N (nn h m (k + 1) 0))
    (p : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4) (y : Site (nn h m (k + 1) 1)) :
    firstFormLiftT U p μ (y.cast (nn_succ_succ h m k 0)) =
      straightLiftT U (Nat.succ_pos k) ⊤ p μ y := by
  rw [firstFormLiftT_eq]
  exact Form1.cast_apply_cast (nn_succ_succ h m k 0) (straightLiftT U (Nat.succ_pos k) ⊤ p) μ y

/-- `Q^{(2)}_1` at a site of run A reads the `2`-form within `5h` of the site. -/
theorem firstQ2_apply_congr (U : Config N (nn h m (k + 1) 0)) {F F' : Form2 N (nn h m (k + 1) 0)}
    {μ ν : Fin 4} {y : Site (nn h m (k + 1) 1)}
    (hF : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 5 * h) →
      F μ ν (ofs (up h m (k + 1) 0 y) w) = F' μ ν (ofs (up h m (k + 1) 0 y) w)) :
    firstQ2 U F μ ν (y.cast (nn_succ_succ h m k 0)) =
      firstQ2 U F' μ ν (y.cast (nn_succ_succ h m k 0)) := by
  rw [firstQ2_apply, firstQ2_apply, Form2.cast_apply_cast, Form2.cast_apply_cast,
    Q2step_apply_congr U hF]

/-- `Q'_1` at a site of run A reads the `0`-form within `h` of the site. -/
theorem firstQp_apply_congr (U : Config N (nn h m (k + 1) 0)) {l l' : Form0 N (nn h m (k + 1) 0)}
    {y : Site (nn h m (k + 1) 1)}
    (hl : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ h) →
      l (ofs (up h m (k + 1) 0 y) w) = l' (ofs (up h m (k + 1) 0 y) w)) :
    firstQp U l (y.cast (nn_succ_succ h m k 0)) =
      firstQp U l' (y.cast (nn_succ_succ h m k 0)) := by
  rw [firstQp_apply, firstQp_apply, Form0.castₗ_apply_cast,
    Form0.castₗ_apply_cast, QpStep_apply_congr U hl]

/-- `𝓛ᵀ` at a bond of run A reads the `1`-form within `9h + 3` of the first end. -/
theorem firstFormLiftT_apply_congr (U : Config N (nn h m (k + 1) 0))
    {p p' : Form1 N (nn h m (k + 1) 0)} {y : Site (nn h m (k + 1) 1)}
    (hp : ∀ κ b, dinf b (up h m (k + 1) 0 y) ≤ 9 * h + 3 → p κ b = p' κ b) (μ : Fin 4) :
    firstFormLiftT U p μ (y.cast (nn_succ_succ h m k 0)) =
      firstFormLiftT U p' μ (y.cast (nn_succ_succ h m k 0)) := by
  rw [firstFormLiftT_apply_cast, firstFormLiftT_apply_cast]
  exact straightLiftT_congr_form _ U y hp μ

end MultiscaleAverages

/-! ### The map of the sources -/

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- **The map `Π` of the sources is local** (Supplement `eq:divergence-source-map`): its value at a
site `x` of run A reads the source of run B at the sites within `5a₀` of `x` only. -/
theorem sourceMap_congr (U : Config N (SequenceAverages.N0 sh.fine))
    {𝔰 𝔰' : Form2 N (SequenceAverages.N0 sh.fine) × Form0 N (SequenceAverages.N0 sh.fine) ×
      Form1 N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)}
    (h : ∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 5 * a0 A →
      (∀ i j, 𝔰.1 i j z = 𝔰'.1 i j z) ∧ 𝔰.2.1 z = 𝔰'.2.1 z ∧ ∀ i, 𝔰.2.2 i z = 𝔰'.2.2 i z) :
    (∀ i j, (sh.sourceMap U 𝔰).1 i j x = (sh.sourceMap U 𝔰').1 i j x) ∧
      (sh.sourceMap U 𝔰).2.1 x = (sh.sourceMap U 𝔰').2.1 x ∧
      ∀ i, (sh.sourceMap U 𝔰).2.2 i x = (sh.sourceMap U 𝔰').2.2 i x := by
  obtain ⟨y, rfl⟩ : ∃ y : Site (nn (hS A) A.mT (A.k + 1) 1),
      y.cast (nn_succ_succ (hS A) A.mT A.k 0) = x :=
    (Site.castEquiv (nn_succ_succ (hS A) A.mT A.k 0)).surjective x
  have key (z : Site (SequenceAverages.N0 sh.fine))
      (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 9 * hS A + 3) := h z (by
    have hL : A.L = 2 * hS A + 1 := L_eq A
    have hd : (dinf z (up (hS A) A.mT (A.k + 1) 0 y) : ℝ) ≤ 5 * A.L := by
      exact_mod_cast hz.trans (by omega)
    rw [← sh.ef_up]
    refine ((dist_eq_norm _ _).trans (GridMaps.norm_ef_sub (S := sh.fine) z _)).trans_le ?_
    rw [← L_mul_a0_fine (s := sh), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (a0_pos sh.fine).le)
  have hofs {r : ℕ} (hr : r ≤ 9 * hS A + 3) (w : Fin 4 → ℤ) (hw : ∀ i, |w i| ≤ (r : ℤ)) :=
    key (ofs (up (hS A) A.mT (A.k + 1) 0 y) w)
      ((GridMaps.dinf_ofs_le (S := sh.fine) _ hw).trans hr)
  refine ⟨fun i j ↦ firstQ2_apply_congr (h := hS A) (m := A.mT) (k := A.k) U fun w hw ↦ ?_,
    firstQp_apply_congr (h := hS A) (m := A.mT) (k := A.k) U fun w hw ↦ ?_,
    firstFormLiftT_apply_congr (h := hS A) (m := A.mT) (k := A.k) U fun κ b hb ↦ (key b hb).2.2 κ⟩
  · exact (hofs (r := 5 * hS A) (by omega) w (by exact_mod_cast hw)).1 i j
  · exact (hofs (r := hS A) (by omega) w hw).2.1

end Lattices.SeqDom.IsLocalShift

/-! ### The currents -/

namespace WalkLocal

variable {S : SeqDom}

/-- **The current of a source is local** (Core `def:divergence-kinds`(iv)): `D^*K + Dψ + p` at a
bond reads the source within the distance `a₀` of the first end only. -/
theorem retainedTripleSource_congr (U : Config N (SequenceAverages.N0 S))
    {𝔰 𝔰' : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)} {x : Site (SequenceAverages.N0 S)}
    (h : ∀ z, dist (S.ef z) (S.ef x) ≤ a0 S →
      (∀ i j, 𝔰.1 i j z = 𝔰'.1 i j z) ∧ 𝔰.2.1 z = 𝔰'.2.1 z ∧ ∀ i, 𝔰.2.2 i z = 𝔰'.2.2 i z)
    (μ : Fin 4) :
    retainedTripleSource U 𝔰 μ x = retainedTripleSource U 𝔰' μ x := by
  have h' (z) (hz : dinf z x ≤ 1) := h z (by
    rw [dist_eq_norm, GridMaps.norm_ef_sub]
    exact mul_le_of_le_one_left (a0_pos S).le (by exact_mod_cast hz))
  have h₀ := h x ((dist_self _).trans_le (a0_pos S).le)
  have h₁ (ν) := h' (x - unit _ ν) (dinf_sub_unit x ν)
  simp only [retainedTripleSource, landauDivergenceCurrent, Pi.add_apply, Ds2, D0, Dbw, Dfw, h₀.1,
    h₀.2.1, h₀.2.2, fun ν ↦ (h₁ ν).1, (h' _ (dinf_add_unit x μ)).2.1]

/-- **The `1`-form of a source reads the configuration at the bonds next to a site** (Core
`def:differences`): two configurations which agree at the bonds which begin within `a₀` of `x` give
the same value at the bonds which begin at `x`. -/
theorem retainedTripleSource_congr_of_dist {V V' : Config N (SequenceAverages.N0 S)}
    (𝔰 : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) {x : Site (SequenceAverages.N0 S)}
    (h : ∀ z, dist (S.ef z) (S.ef x) ≤ a0 S → ∀ ν, V ν z = V' ν z) :
    retainedTripleSource V 𝔰 μ x = retainedTripleSource V' 𝔰 μ x := by
  have h₀ : V μ x = V' μ x := h x ((dist_self _).trans_le (a0_pos S).le) μ
  have hK : Ds2 (PairConcrete.aC S) V 𝔰.1 μ x = Ds2 (PairConcrete.aC S) V' 𝔰.1 μ x :=
    Ds2_congr_stencil
      (fun ν _ ↦ h _ ((dist_comm _ _).trans_le (WalkFamilies.dist_ef_sub_unit x ν)) ν)
      fun _ _ ↦ ⟨rfl, rfl⟩
  have hψ : D0 (PairConcrete.aC S) V 𝔰.2.1 μ x = D0 (PairConcrete.aC S) V' 𝔰.2.1 μ x := by
    rw [D0, D0, Dfw, Dfw, h₀]
  exact congrArg₂ (fun A B ↦ A + B + 𝔰.2.2 μ x) hK hψ

/-- The compression to a set reads a `1`-form at the bonds of the set only (Core
`def:operator-triple`). -/
theorem retainedTripleCompress_congr [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {Z : Set (Tor (ellT S.L S.mT))} {f g : Form1 N (SequenceAverages.N0 S)}
    (h : ∀ μ, ∀ x ∈ bondsOf (S.ef ⁻¹' Z) μ, f μ x = g μ x) :
    retainedTripleCompress hG Z f = retainedTripleCompress hG Z g := by
  refine Subtype.ext (funext fun μ ↦ funext fun x ↦ ?_)
  change (bondsOf _ μ).indicator (fun y ↦ piProj hG (f μ y)) x =
    (bondsOf _ μ).indicator (fun y ↦ piProj hG (g μ y)) x
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Z) μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h μ x hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

end WalkLocal

end CoreLean
