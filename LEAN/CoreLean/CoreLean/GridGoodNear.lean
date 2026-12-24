module

public import CoreLean.LACubeData
public import CoreLean.CubeCovOne2
public import CoreLean.GridC2a
public import CoreLean.SFAnalytic
public import CoreLean.RetainedBackgroundFieldStatement
public import CoreLean.RetainedSupportRestriction

@[expose] public section

/-! # Configurations near the trivial one are good

The averages, the moved averages, and the layer configurations depend analytically on the data where the averaging cones are good, and
at the trivial configuration they are trivial (`mpow_oneC`, `qGood1_oneC`, `goodAt_oneC`). Hence they are good for all data in a
neighbourhood of `0` (`eventually_goodAt_family`). The comparison solutions of the charts of the cubes are analytic in their data,
and the identity of the two charts is proved on a small real ball, so that a neighbourhood of `0` is sufficient there.
* `levGood_oneC`: the averages of the trivial configuration;
* `eventually_levGood`: `U(p)` near the trivial configuration;
* `eventually_levGood_support`: the restriction of `e^{iaA}` to a support, for `A` near `0`;
* `eventually_dataGood`: the moved data `e^{iB}V₀`, for good data `V₀` and `B` near `0`. -/

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices SFAnalytic SFCov LevelsBridge SequenceOperators SequenceIndex SequenceAverages LatticePaths MultiscaleAverages RelativeAverage AverageHolo Filter
  RetainedGauge RetainedSmallField RetainedVariational

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma levGood_oneC (S : SeqDom) {J : ℕ} (_hJ : J ≤ S.k) (x : Site (nn (hS S) S.mT S.k 0)) :
    LevGood (hS S) S.mT S.k (oneC : Config N (nn (hS S) S.mT S.k 0)) x J := fun l _ w _ => by
  rw [show Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) oneC l = oneC from
    mpow_oneC (N := N) (hS S) S.mT S.k l]
  exact ⟨goodAt_oneC _ _, fun κ => loopsGood_oneC _ _ _⟩

lemma eventually_levGood (S : SeqDom) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (U : E → Config N (nn (hS S) S.mT S.k 0))
    {p₀ : E} (hU : ∀ μ z, AnalyticAt ℂ (fun p => (U p μ z : Mat)) p₀) (h1 : U p₀ = oneC) :
    ∀ᶠ p in 𝓝 p₀, ∀ (J : ℕ), J ≤ S.k → ∀ x, LevGood (hS S) S.mT S.k (U p) x J := by
  have h : ∀ᶠ p in 𝓝 p₀, ∀ (l : Fin (S.k + 1)) (w : Site (nn (hS S) S.mT S.k l)),
      GoodAt (Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (U p) l) w (hS S) ∧
        ∀ κ, LoopsGood (Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (U p) l) w κ (hS S) := by
    refine eventually_all.2 fun l => eventually_all.2 fun w => ?_
    have hd : ∀ μ z, DifferentiableAt ℂ (fun p =>
        ((Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (U p) l μ z : Matˣ) : Mat)) p₀ := fun μ z =>
      (Mpow_analyticAt U hU hn l (Nat.lt_succ_iff.1 l.2) μ z (by rw [h1]; exact qGood1_oneC _ _ _ _ _ _)).differentiableAt
    have h0 : Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) l = oneC := by rw [h1]; exact mpow_oneC (N := N) (hS S) S.mT S.k l
    refine (eventually_goodAt_family _ hd (by rw [h0]; exact goodAt_oneC _ _)).and (eventually_all.2 fun κ => ?_)
    exact eventually_loopsGood_family _ hd (by rw [h0]; exact loopsGood_oneC _ _ _)
  filter_upwards [h] with p hp J hJ x l hl w _ using hp ⟨l, by omega⟩ w

lemma eventually_levGood_support [NeZero N] (S : SeqDom) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (W : Set (Site (SequenceAverages.N0 S))) (a : ℂ) :
    ∀ᶠ A in 𝓝 (0 : Form1 N (SequenceAverages.N0 S)), ∀ (J : ℕ), J ≤ S.k → ∀ x, LevGood (hS S) S.mT S.k
      (supportedConfigValue S W (restrictSupport S W (moveC oneC (a • A)))) x J := by
  refine eventually_levGood S hn (fun A : Form1 N (SequenceAverages.N0 S) =>
    supportedConfigValue S W (restrictSupport S W (moveC oneC (a • A)))) (fun μ z => ?_) ?_
  · unfold supportedConfigValue
    by_cases h : (μ, z) ∈ supportBondSet S W
    · simp only [h, dite_true]
      have hc : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) => A μ z) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) z).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) μ)).analyticAt 0
      have he : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) => NormedSpace.exp (Complex.I • (a • A μ z))) 0 :=
        (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((hc.const_smul (c := a)).const_smul (c := Complex.I))
      exact he.mul analyticAt_const
    · simp only [h, dite_false]
      exact analyticAt_const
  · funext μ z
    unfold supportedConfigValue
    split_ifs
    · show moveC oneC (a • (0 : Form1 N (SequenceAverages.N0 S))) μ z = _
      rw [smul_zero, AverageHolo.moveC_zero]
    · rfl

lemma eventually_dataGood [NeZero N] (S : SeqDom) (V₀ : LBond S → Matˣ) (h₀ : WGrid.DataGood S V₀) :
    ∀ᶠ B in 𝓝 (0 : LBond S → Mat), WGrid.DataGood S (retainedBackgroundMovedData V₀ B) := by
  have h : ∀ᶠ B in 𝓝 (0 : LBond S → Mat), ∀ (n : Fin (S.k + 1)) (y : Site (nn (hS S) S.mT S.k n)),
      GoodAt (layerConfig S (retainedBackgroundMovedData V₀ B) n) y (hS S) := by
    refine eventually_all.2 fun n => eventually_all.2 fun y => eventually_goodAt_family _ (fun μ x => ?_) ?_
    · unfold layerConfig
      by_cases hq : IsLayerBond S (n, levelPoint S n x, μ)
      · simp only [hq, dite_true]
        have hc : AnalyticAt ℂ (fun B : LBond S → Mat => B ⟨_, hq⟩) 0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) ⟨_, hq⟩).analyticAt 0
        have he : AnalyticAt ℂ (fun B : LBond S → Mat => NormedSpace.exp (Complex.I • B ⟨_, hq⟩)) 0 :=
          (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (hc.const_smul (c := Complex.I))
        exact (he.mul analyticAt_const).differentiableAt
      · simp only [hq, dite_false]
        exact differentiableAt_const _
    · have e : retainedBackgroundMovedData V₀ 0 = V₀ := funext fun c => by
        show expU (Complex.I • (0 : Mat)) * V₀ c = V₀ c
        rw [smul_zero, show expU (0 : Mat) = 1 from Units.ext (by simp), one_mul]
      rw [e]
      exact h₀ n (Nat.lt_succ_iff.1 n.2) y
  filter_upwards [h] with B hB n hn y using hB ⟨n, by omega⟩ y

/-- **The data of the trivial configuration are good.** -/
lemma dataGood_one (S : SeqDom) : WGrid.DataGood S (layerData S (oneC : Config N (SequenceAverages.N0 S))) := fun n _ y => by
  have e : layerConfig S (layerData S (oneC : Config N (SequenceAverages.N0 S))) n = oneC := by
    funext μ x
    unfold layerConfig
    dsimp only
    split_ifs with hq
    · exact congrFun (congrFun (mpow_oneC (N := N) (hS S) S.mT S.k n) _) _
    · rfl
  rw [e]
  exact goodAt_oneC _ _

/-- **The radius of goodness of a solution**: for good reference data `V₀` and a solution `φ(B)` tending to `0` with `B`, there is a
radius below which the moved data are good, the averages of the trivial configuration moved by `aφ(B)` satisfy `RemBox` at all
bonds, and the averages of `e^{iaφ(B)}` restricted to the support are good. -/
lemma exists_good_radius [NeZero N] (S : SeqDom) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (V₀ : LBond S → Matˣ)
    (h₀ : WGrid.DataGood S V₀) (W : Set (Site (SequenceAverages.N0 S)))
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)) (hφ : Tendsto φ (𝓝 0) (𝓝 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ B, ‖B‖ < ρ → WGrid.DataGood S (retainedBackgroundMovedData V₀ B) ∧
      (∀ c : LBond S, RemBox (hS S) S.mT S.k (oneC : Config N (SequenceAverages.N0 S)) (PairConcrete.aC S • φ B) c.1.1
        (crd S c.1.1 (S.ef (BlockFormDirichlet.LayerBump.initialFine S c))) 0) ∧
      ∀ (J : ℕ), J ≤ S.k → ∀ x, LevGood (hS S) S.mT S.k
        (supportedConfigValue S W (restrictSupport S W (moveC oneC (PairConcrete.aC S • φ B)))) x J := by
  have hφa : Tendsto (fun B => PairConcrete.aC S • φ B) (𝓝 0) (𝓝 (0 : Form1 N (SequenceAverages.N0 S))) := by
    have h := hφ.const_smul (PairConcrete.aC S)
    rwa [smul_zero] at h
  have e3 : ∀ᶠ F in 𝓝 (0 : Form1 N (SequenceAverages.N0 S)), ∀ c : LBond S,
      RemBox (hS S) S.mT S.k (oneC : Config N (SequenceAverages.N0 S)) F c.1.1
        (crd S c.1.1 (S.ef (BlockFormDirichlet.LayerBump.initialFine S c))) 0 :=
    eventually_all.2 fun c => eventually_remBox _ _ _ c.property.1 _ _ fun v _ => levGood_oneC S c.property.1 _
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 ((eventually_dataGood S V₀ h₀).and
    ((hφa.eventually e3).and (hφ.eventually (eventually_levGood_support S hn W (PairConcrete.aC S)))))
  exact ⟨ρ, hρ, fun B hB => hb (by rwa [dist_zero_right])⟩

end GridMaps
end CoreLean

end

end
