module

public import CoreLean.WilsonLoop.Core.BondPolymers
public import CoreLean.WilsonLoop.Core.CentralTermLink
public import CoreLean.WilsonLoop.Core.CoordinatesLink
public import CoreLean.WilsonLoop.Core.StepBackgroundTerms
public import CoreLean.WilsonLoop.Core.StepPolymerParts

@[expose] public section

/-!
# The terms `𝖹(X)` in the two layers

Core, `eq:jacobian-polymer`, and the proof of `thm:step-density`: for a polymer `X` in the region of a step the sum of the numbers `𝗓_c` over the bonds with `X_c = X`,
at the reference field of the step, is the term `𝖹(X)` of the step at the restriction of its background.

* `Xc_eq_iff_jacobianCubes`: the bonds with `X_c = X` are the same.
* `FluctStep.Zd_eq_centralPolymer`: the equality of the terms.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField WalkFamilies Blocks

/-- The distance of a coordinate from an integer does not change when the lattice is read with another description of its size. -/
theorem cd_natCast_sub_cast {n n' : ℕ} (e : n = n') (a : ℕ) (y : Site n) (ν : Fin 4) :
    cd (((a : ℕ) : ZMod n) - y ν) = cd (((a : ℕ) : ZMod n') - (y.cast e) ν) := by
  subst e
  rfl

variable {S : SeqDom} {n : ℕ}

/-- **The bonds with `X_c = X`** are the same for the set `X_c` of points and the set `X_c` of cubes. -/
theorem Xc_eq_iff_jacobianCubes (hn : n + 1 ≤ S.k) {m : ℕ} [NeZero (S.L * m)] (e : m = nn (hS S) S.mT S.k (n + 1)) {g : CubeGrid (S.L * m)}
    (hside : g.side = upperSide S) (hnum : g.num = scaleCells S (n + 1)) {W : Finset (scaleGrid S (n + 1)).Idx} {W' : Finset g.Idx}
    (hW : ∀ (c : (scaleGrid S (n + 1)).Idx) (c' : g.Idx), (∀ ν, (c ν).val = (c' ν).val) → (c ∈ W ↔ c' ∈ W'))
    (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) :
    PairTerms.Xc S n (levelPoint S (n + 1) c.2) = gset S (n + 1) W ↔ g.jacobianCubes S.L (S.L ^ S.mM) (c.1, c.2.cast e.symm) = W' := by
  subst e
  haveI : NeZero (scaleCells S (n + 1)) := ⟨hnum ▸ NeZero.ne g.num⟩
  unfold CubeGrid.jacobianCubes
  rw [← levelPoint_up S hn c.2, Xc_eq_gset_iff hn, ballCubes_eq_iff, hside]
  have h1 : ∀ (a : ℕ) ν, cd (((a : ℕ) : ZMod (nn (hS S) S.mT S.k n)) - (up (hS S) S.mT S.k n c.2) ν) =
      cd (((a : ℕ) : ZMod (S.L * nn (hS S) S.mT S.k (n + 1))) - (scaleSite S.L c.2) ν) := fun a ν => by
    rw [scaleSite_eq_cast_up hn (S.nn_eq_L_mul hn)]
    exact cd_natCast_sub_cast (S.nn_eq_L_mul hn) a _ ν
  constructor
  · intro h c'
    have hv : ∀ ν, (((c' ν).val : ℕ) : ZMod (scaleCells S (n + 1))).val = (c' ν).val := fun ν => ZMod.val_cast_of_lt (hnum ▸ ZMod.val_lt (c' ν))
    refine (hW (fun ν => (((c' ν).val : ℕ) : ZMod (scaleCells S (n + 1)))) c' hv).symm.trans ((h _).trans (forall_congr' fun ν => ?_))
    exact iff_of_eq ((congrArg (fun a : ℕ => cd (((upperSide S * a : ℕ) : ZMod (nn (hS S) S.mT S.k n)) - (up (hS S) S.mT S.k n c.2) ν) ≤
      (upperSide S - 1) / 2 + S.L ^ S.mM) (hv ν)).trans (congrArg (· ≤ (upperSide S - 1) / 2 + S.L ^ S.mM) (h1 (upperSide S * (c' ν).val) ν)))
  · intro h d
    have hv : ∀ ν, (((d ν).val : ℕ) : ZMod g.num).val = (d ν).val := fun ν => ZMod.val_cast_of_lt (hnum ▸ ZMod.val_lt (d ν))
    refine (hW d (fun ν => (((d ν).val : ℕ) : ZMod g.num)) fun ν => (hv ν).symm).trans ((h _).trans (forall_congr' fun ν => ?_))
    exact iff_of_eq ((congrArg (fun a : ℕ => cd (((upperSide S * a : ℕ) : ZMod (S.L * nn (hS S) S.mT S.k (n + 1))) - (scaleSite S.L c.2) ν) ≤
      (upperSide S - 1) / 2 + S.L ^ S.mM) (hv ν)).trans (congrArg (· ≤ (upperSide S - 1) / 2 + S.L ^ S.mM) (h1 (upperSide S * (d ν).val) ν).symm))

end WilsonLoop

namespace WalkFamilies.FluctStep

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra ActStep
open CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)

/-- **The term `𝖹(X)` of the step at the restriction of its background** is the sum of the numbers `𝗓_c` over the bonds of `𝖼(Ω_{n+1})` with `X_c = X`, at a
configuration `V` which agrees with the average of the background on the blocks of these bonds. -/
theorem Zd_eq_centralPolymer (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {r : ℝ} (hr : G.IsLogRadius r)
    (hrr : 𝔫.rM = avgHoloRadius r 𝒢.S.L) {Br : ℝ} (hBr : 1 ≤ Br) {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : X.gs W ⊆ 𝒢.Λ)
    {m : ℕ} [NeZero m] [NeZero (𝒢.S.L * m)] (e : m = nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1)) (h : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n = 𝒢.S.L * m) {g : CubeGrid (𝒢.S.L * m)}
    (hside : g.side = upperSide 𝒢.S) (hnum : g.num = scaleCells 𝒢.S (n + 1)) {W' : Finset g.Idx}
    (hWW : ∀ (c : (scaleGrid 𝒢.S (n + 1)).Idx) (c' : g.Idx), (∀ ν, (c ν).val = (c' ν).val) → (c ∈ W ↔ c' ∈ W'))
    {T : CoordinateSets 𝒢.S.L m} {V : Config N (𝒢.S.L * m)}
    (hT : ∀ c : Bd 𝒢.S (n + 1), levelPoint 𝒢.S (n + 1) c.2 ∈ 𝒢.S.Ω (n + 1) → (c.1, c.2.cast e.symm) ∈ T.coarse)
    (hV : ∀ c ∈ T.coarse, ∀ τ w, blockPair 𝒢.S.L c.1 c.2 w → blockPair 𝒢.S.L c.1 c.2 (w + unit _ τ) → X.avg.cast h τ w = V τ w) :
    X.Zd Br hBr (X.gs W) (𝒢.bg (X.gs W)) = ((centralPolymer hG r 𝒢.S.L g (𝒢.S.L ^ 𝒢.S.mM) V T.coarse W' : ℝ) : ℂ) := by
  have hGc : IsClosed G.mats := GaugeGroup.isClosed_mats G
  have hj : n < 𝒢.S.k := 𝒢.step.lt_k
  rw [X.Zd_bg hBr hW]
  subst e
  have hΩ : ∀ c : Bd 𝒢.S (n + 1), PairTerms.Xc 𝒢.S n (levelPoint 𝒢.S (n + 1) c.2) = X.gs W → levelPoint 𝒢.S (n + 1) c.2 ∈ 𝒢.S.Ω (n + 1) := fun c hc =>
    X.inner.sub (hW (hc ▸ PairTerms.Xc_ball n _ _ (by rw [dist_self]; exact (gridSide_pos 𝒢.S 𝒢.S.mM n).le)))
  have hiff := Xc_eq_iff_jacobianCubes (n := n) hj rfl hside hnum hWW
  unfold centralPolymer
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr (Finset.ext fun c => ?_) fun c hc => ?_
  · rw [mem_filter, mem_filter, and_iff_right (mem_univ c)]
    exact ⟨fun hc => ⟨hT c (hΩ c hc), (hiff c).1 hc⟩, fun hc => (hiff c).2 hc.2⟩
  · have hcΩ := hΩ c ((hiff c).2 (mem_filter.1 hc).2)
    have h1 : unitQc r 𝒢.S.L (X.avg.cast h) c = unitQc r 𝒢.S.L V c :=
      unitQc_congr_config 𝒢.S.L_odd (two_le_nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1)) (hV c (mem_filter.1 hc).1)
    refine (X.zJ_avg_eq hGc hconn hr hrr (Or.inl hcΩ)).trans (congrArg _ ?_)
    unfold realJacobianTerm unitQcLie
    rw [h1]

/-- **The term `𝖹(X)` of every polymer** is the sum of the numbers `𝗓_c` over the bonds of `𝖼(Ω_{n+1})` with `X_c = X`, at the average of the background. -/
theorem centralPolymer_eq_sum (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {r : ℝ} (hr : G.IsLogRadius r)
    (hrr : 𝔫.rM = avgHoloRadius r 𝒢.S.L) {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}
    {m : ℕ} [NeZero m] [NeZero (𝒢.S.L * m)] (e : m = nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1)) (h : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n = 𝒢.S.L * m) {g : CubeGrid (𝒢.S.L * m)}
    (hside : g.side = upperSide 𝒢.S) (hnum : g.num = scaleCells 𝒢.S (n + 1)) {W' : Finset g.Idx}
    (hWW : ∀ (c : (scaleGrid 𝒢.S (n + 1)).Idx) (c' : g.Idx), (∀ ν, (c ν).val = (c' ν).val) → (c ∈ W ↔ c' ∈ W'))
    {T : CoordinateSets 𝒢.S.L m} {V : Config N (𝒢.S.L * m)} (hT : ∀ c : Bd 𝒢.S (n + 1), c ∈ cO 𝒢.S n ↔ (c.1, c.2.cast e.symm) ∈ T.coarse)
    (hV : ∀ c ∈ T.coarse, ∀ τ w, blockPair 𝒢.S.L c.1 c.2 w → blockPair 𝒢.S.L c.1 c.2 (w + unit _ τ) → X.avg.cast h τ w = V τ w) :
    ((centralPolymer hG r 𝒢.S.L g (𝒢.S.L ^ 𝒢.S.mM) V T.coarse W' : ℝ) : ℂ) =
      ∑ c ∈ Finset.univ.filter (fun c : Bd 𝒢.S (n + 1) => c ∈ cO 𝒢.S n ∧ PairTerms.Xc 𝒢.S n (levelPoint 𝒢.S (n + 1) c.2) = gset 𝒢.S (n + 1) W),
        JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S) := by
  have hGc : IsClosed G.mats := GaugeGroup.isClosed_mats G
  have hj : n < 𝒢.S.k := 𝒢.step.lt_k
  subst e
  have hiff := Xc_eq_iff_jacobianCubes (n := n) hj rfl hside hnum hWW
  unfold centralPolymer
  rw [Complex.ofReal_sum]
  refine (Finset.sum_congr (Finset.ext fun c => ?_) fun c hc => ?_).symm
  · rw [mem_filter, mem_filter, and_iff_right (mem_univ c)]
    exact and_congr (hT c) (hiff c)
  · have hc' := (mem_filter.1 hc).1
    have h1 : unitQc r 𝒢.S.L (X.avg.cast h) c = unitQc r 𝒢.S.L V c :=
      unitQc_congr_config 𝒢.S.L_odd (two_le_nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1)) (hV c hc')
    refine (X.zJ_avg_eq hGc hconn hr hrr ((hT c).2 hc')).trans (congrArg _ ?_)
    unfold realJacobianTerm unitQcLie
    rw [h1]

end WalkFamilies.FluctStep

end CoreLean

end
