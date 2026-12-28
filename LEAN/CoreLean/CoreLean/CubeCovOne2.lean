module

public import CoreLean.MW2f3a
public import CoreLean.CubeCovOne

@[expose] public section

/-! # `prop:cube-gauge`, CG7c-a2: the constraint and the norm at the trivial configuration

Proof of `prop:cube-gauge`, "The covariance (iii)", continued. At the trivial configuration and for a constant
transformation `c`:
* the cone conditions `QGood1` hold at every level (`qGood1_oneC`);
* the linear average `Q` commutes with `Ad_c` (`Qseq_gauge`): `Qseq_oneC_AdF1`;
* the nonlinear part `B^{(j)}` of the constraint commutes with `Ad_c` near `0` (`Bseq_gauge_chart`), hence so do the
  remainder `𝖢` and the constraint `Q + 𝖢` of the linearising chart (`linearisingConstraint_AdF1_germ`), the
  scalings by `a₀` and `a_j` commuting with `Ad_c`;
* for a unitary `c` the norm `‖·‖_{∞,*}` at `id` is invariant (`landauFieldNorm_AdF1`): `Ad_c` is an isometry of
  `M_N(ℂ)` with the operator norm (`norm_Ad_unitary`) and commutes with the differences at `id` (`Dfw_gauge`).
* `qGood1_oneC`, `Qseq_oneC_AdF1`, `remMap_oneC_AdF1_germ`, `linearisingConstraint_AdF1_germ`,
  `landauValueNorm_congr_norm`, `landauFieldNorm_AdF1`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The cone conditions at the trivial configuration. -/
theorem qGood1_oneC (h m k : ℕ) [∀ l, NeZero (nn h m k l)] :
    ∀ j κ (y : Site (nn h m k j)), SFCov.QGood1 h m k (oneC : Config N (nn h m k 0)) j κ y := by
  intro j
  induction j with
  | zero => intro _ _; trivial
  | succ j ih =>
    intro κ y
    refine ⟨?_, ?_, ?_, fun ρ z _ => ih ρ z⟩
    · rw [mpow_oneC]; exact goodAt_oneC _ _
    · rw [mpow_oneC]; exact goodAt_oneC _ _
    · rw [mpow_oneC]; exact loopsGood_oneC _ _ _

variable [NeZero N]

/-- **The linear average commutes with a constant transformation at `id`.** -/
theorem Qseq_oneC_AdF1 (S : SeqDom) {c : GLN} (hc : ∀ X : Mat, ‖Ad c X‖ ≤ 2 * ‖X‖)
    (A : Form1 N (SequenceAverages.N0 S)) (b : LBond S) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 S))
        (AdF1 (fun _ => c) A) b =
      Ad c (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) oneC A b) := by
  have h := SFCov.Qseq_gauge (S := S) (oneC : Config N (SequenceAverages.N0 S)) (fun _ => c) (fun _ X => hc X)
    (fun j _ y => by rw [mpow_oneC]; exact goodAt_oneC _ _)
    (fun j _ y κ => by rw [mpow_oneC]; exact loopsGood_oneC _ _ _) A b
  rw [oneC_gauge_const] at h
  exact h

/-- **The nonlinear part of the constraint commutes with a constant transformation near `0`.** -/
theorem remMap_oneC_AdF1_germ (S : SeqDom) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (c : GLN)
    (b : LBond S) :
    ∀ᶠ A in 𝓝 (0 : Form1 N (SequenceAverages.N0 S)),
      remMap S (fun _ => True) (fun W => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 S)) b
          (AdF1 (fun _ => c) A) =
        Ad c (remMap S (fun _ => True) (fun W => LogM (W : Mat)) oneC b A) := by
  have h := WalkFamilies.Bseq_gauge_chart (h := hS S) (m := S.mT) (k := S.k) hn
    (oneC : Config N (SequenceAverages.N0 S)) (fun _ => c) b.1.1 b.property.1 b.1.2.2 (crd S b.1.1 b.1.2.1)
    (qGood1_oneC _ _ _ _ _ _) (by rw [oneC_gauge_const]; exact qGood1_oneC _ _ _ _ _ _)
  rw [oneC_gauge_const] at h
  have hT : Tendsto (fun A : Form1 N (SequenceAverages.N0 S) => aC S • A) (𝓝 0) (𝓝 0) := by
    have := (continuous_const_smul (aC S)).tendsto (0 : Form1 N (SequenceAverages.N0 S))
    rwa [smul_zero] at this
  filter_upwards [hT.eventually h] with A hA
  unfold remMap
  have e : aC S • AdF1 (fun _ => c) A = AdF1 (fun _ => c) (aC S • A) := by
    funext μ x
    simp only [AdF1, Pi.smul_apply]
    rw [Ad_smul]
  rw [e]
  exact hA

/-- **The constraint of the linearising chart commutes with a constant transformation near `0`.** -/
theorem linearisingConstraint_AdF1_germ (S : SeqDom) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (ΩD : Set (Tor (ellT S.L S.mT))) {c : GLN} (hc : ∀ X : Mat, ‖Ad c X‖ ≤ 2 * ‖X‖) :
    ∀ᶠ A in 𝓝 (0 : Form1 N (SequenceAverages.N0 S)),
      retainedLinearisingConstraint ΩD (oneC : Config N (SequenceAverages.N0 S)) (AdF1 (fun _ => c) A) =
        fun b => Ad c (retainedLinearisingConstraint ΩD oneC A b) := by
  have hall : ∀ᶠ A in 𝓝 (0 : Form1 N (SequenceAverages.N0 S)), ∀ b : LBond S,
      remMap S (fun _ => True) (fun W => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 S)) b
          (AdF1 (fun _ => c) A) =
        Ad c (remMap S (fun _ => True) (fun W => LogM (W : Mat)) oneC b A) :=
    Filter.eventually_all.2 fun b => remMap_oneC_AdF1_germ S hn c b
  filter_upwards [hall] with A hA
  funext b
  have hQ := Qseq_oneC_AdF1 S hc A b.val
  have hR := hA b.val
  simp only [retainedLinearisingConstraint, retainedLinearisingAverage, retainedConstraintRemainder,
    RemainderLink.Cseq, RemainderLink.Lseq_apply, Pi.add_apply, LinearMap.pi_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_proj, Function.eval]
  rw [hQ, hR, Ad_add, Ad_smul, Ad_sub, Ad_smul]

/-- A sup norm of the weighted values depends only on the norms of the values. -/
theorem landauValueNorm_congr_norm {T : SeqDom} {ι : Type*} (w : Bp T → ℝ) (σ : ℝ)
    {f g : ι → Site (SequenceAverages.N0 T) → Mat} (h : ∀ i x, ‖f i x‖ = ‖g i x‖) :
    landauValueNorm w σ f = landauValueNorm w σ g := by
  unfold landauValueNorm
  congr 1
  ext t
  simp only [Set.mem_setOf_eq, h]

/-- **`‖Ad_cA‖_{∞,*} = ‖A‖_{∞,*}` at `id`** for a unitary constant `c`. -/
theorem landauFieldNorm_AdF1 {G : GaugeGroup N} (T : SeqDom) {c : GLN} (hc : c ∈ G.carrier)
    (w : Bp T → ℝ) (A : Form1 N (SequenceAverages.N0 T)) :
    landauFieldNorm (S := T) (oneC : Config N (SequenceAverages.N0 T)) w (AdF1 (fun _ => c) A) =
      landauFieldNorm (S := T) oneC w A := by
  unfold landauFieldNorm
  have h1 : landauValueNorm w (-1) (AdF1 (fun _ => c) A) = landauValueNorm w (-1) A :=
    landauValueNorm_congr_norm w (-1) fun i x => SmallPlaquettes.norm_Ad_unitary G hc (A i x)
  have h2 : landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 => Dfw (aC T) (oneC : Config N (SequenceAverages.N0 T))
        i.1 ((AdF1 (fun _ => c) A) i.2)) =
      landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 => Dfw (aC T) (oneC : Config N (SequenceAverages.N0 T))
        i.1 (A i.2)) := by
    refine landauValueNorm_congr_norm w (-2) fun i x => ?_
    have e := Dfw_gauge (a := aC T) (oneC : Config N (SequenceAverages.N0 T)) (fun _ => c) i.1 (A i.2)
    rw [oneC_gauge_const] at e
    have e' : (AdF1 (fun _ => c) A) i.2 = AdF0 (fun _ => c) (A i.2) := rfl
    rw [e', e]
    exact SmallPlaquettes.norm_Ad_unitary G hc _
  rw [h1, h2]

end RetainedSmallField
end CoreLean

end
