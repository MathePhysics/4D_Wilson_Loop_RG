module

public import CoreLean.LP3f
public import CoreLean.LP5l
public import CoreLean.LP4e
public import CoreLean.LP4f

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4g: the derived configuration at a real point

* `axialRep_eq_blockChainTransport`: a transformation `v` with values in `G`, `id` at the points of the determining set,
  such that `F^v` is in the axial gauge (with the reference `id`), is `W(y, x)` of `F`: along a chain,
  `id = M^m(F^v)_m(x_{m+1}, x_m) = v(x_{m+1})M^m(F)_m(x_{m+1}, x_m)v(x_m)⁻¹` (`block_gauge_child`), and the product of the
  mean transports is `W(y, x)` (`chainTransport_peel`).
* `chart_moved_real`: for a chart at `(U, 𝐔)` whose deviation is real, and `𝐔` itself minimal for its own data (with an
  orbit of that data), `U(B) = 𝐔^{W}` on the bonds of the support, `W = W(y, x)` of `𝐔`: both are minimal for the data
  of `𝐔`, so `U(B) = 𝐔^u` with `u` fixing the determining set (`minimal_gauge_rel`), and `𝐔^u = U(B)` is in the axial
  gauge, so `u = W`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedInteriorParentChain RetainedChainTransport RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

theorem axialRep_chain (S : SeqDom) (F : Cfg[S]) (hF : AxialTransportData G S .mean F) (v : Fine[S] → GLN)
    (hv : IsAxialRepresentative G S .mean (RelativeAverage.oneC : Cfg[S]) F v) (p : BPt S) :
    ∀ r (m : ℕ) (z : Level[S,m]) (hz : levelPoint S m z ∈ S.Δy p.val) (hmr : m + r = p.val.1),
      v (liftSite[S] m z) = chainTransport S .mean F m z r (hmr ▸ p.property.1) := by
  intro r
  induction r with
  | zero =>
    intro m z hz hmr
    show v (liftSite[S] m z) = 1
    have hm : m = p.val.1 := by omega
    subst hm
    rw [at_top_eq_centre S p z hz]
    exact hv.2.1 p
  | succ r ih =>
    intro m z hz hmr
    have hlt : m < p.val.1 := by omega
    have hjk := hlt.trans_le p.property.1
    have hpar := parent_mem_determining_block S p hlt z hz
    have hz' := parentCoordinate_eq_ofs S hjk z
    have H := block_gauge_child S .mean F hF v hv.1 p hlt (parent S m z) hpar (parentCoordinate S m z)
    have hAx := hv.2.2 p m hlt (parent S m z) hpar (parentCoordinate S m z)
    rw [hAx, RetainedGauge.averaged_oneC, ← hz'] at H
    have H1 : (1 : GLN) = v (liftSite[S] (m + 1) (parent S m z)) *
        blockTransport .mean (averaged S F m) (embedSite[S] m (parent S m z)) (hS S) (parentCoordinate S m z) *
        (v (liftSite[S] m z))⁻¹ := (RelativeAverage.trans_oneC _ _ _).symm.trans H
    have H2 : v (liftSite[S] m z) = v (liftSite[S] (m + 1) (parent S m z)) *
        blockTransport .mean (averaged S F m) (embedSite[S] m (parent S m z)) (hS S) (parentCoordinate S m z) := by
      have := congrArg (· * v (liftSite[S] m z)) H1
      simp only [one_mul, inv_mul_cancel_right] at this
      exact this
    rw [H2, ih (m + 1) (parent S m z) hpar (by omega), chainTransport_peel S .mean F m z r]
    unfold parentCoordinate
    rw [dif_pos hjk]
    rfl

/-- **An axial representative with the reference `id` is `W(y, x)`.** -/
theorem axialRep_eq_blockChainTransport (S : SeqDom) (F : Cfg[S]) (hF : AxialTransportData G S .mean F)
    (v : Fine[S] → GLN) (hv : IsAxialRepresentative G S .mean (RelativeAverage.oneC : Cfg[S]) F v) (x : Fine[S]) :
    v x = blockChainTransport S F x :=
  axialRep_chain S F hF v hv (determiningBlockOfFine S x) _ 0 x (mem_determiningBlockOfFine S x) (Nat.zero_add _)

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **The configuration `U(B)` of a chart at a real point** (see the module documentation). -/
theorem chart_moved_real {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM)
    (hBr : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lie) {α : ℝ}
    (hOrb : RetainedSupportedMinimalOrbitAt hG T Yf (layerData T (supportedConfigValue T Yf V)) P.aV0 α)
    (hVmin : SupportedMinimalField T hG Yf P.aV0 (layerData T (supportedConfigValue T Yf V)) V)
    (hF : AxialTransportData G T .mean (supportedConfigValue T Yf V)) :
    restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V)) =
      gaugeSupportedConfig T Yf (blockChainTransport T (supportedConfigValue T Yf V)) V := by
  classical
  set B := supportDeviation hG Q P hm Y U V with hBdef
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, -, hAx, -, hR, -⟩ := hAll B d.small (fun c => GaugeGroup.lie_subset_lieC (hBr c))
  obtain ⟨-, -, -, hmin⟩ := hR hBr
  -- the moved data are the data of `𝐔`
  have hdata : ∀ c ∈ retainedLayerBonds T ((T).ef '' Yf),
      retainedBackgroundMovedData (supportData hG Q P hm Y U) B c = layerData T (supportedConfigValue T Yf V) c := by
    intro c hc
    apply Units.ext
    simp only [retainedBackgroundMovedData, Units.val_mul, expU_val]
    exact exp_deviation d.defined c hc
  have hmin' := (supportedMinimal_congr hdata _).1 hmin
  obtain ⟨u, hu, hfix, hrel⟩ := minimal_gauge_rel hOrb hVmin hmin'
  -- `𝐔^u = U(B)` on the support is in the axial gauge
  have hsCV : supportedConfigValue T Yf (gaugeSupportedConfig T Yf u V) =
      (supportedConfigValue T Yf V).gauge u :=
    supportedConfigValue_gauge_of_fixes_determining T Yf hcol hRM V u hfix
  have hAx1 : InAxialGauge T .mean (RelativeAverage.oneC : Cfg[T]) (d.moved B) :=
    inAxialGauge_oneC_of_axial T hAx d.axial
  have hAx2 : InAxialGauge T .mean (RelativeAverage.oneC : Cfg[T]) ((supportedConfigValue T Yf V).gauge u) := by
    rw [← hsCV]
    refine retained_support_axial_congr Yf hcol hRM RelativeAverage.oneC RelativeAverage.oneC (d.moved B)
      (supportedConfigValue T Yf (gaugeSupportedConfig T Yf u V)) rfl ?_ hAx1
    rw [support_config_restrict]
    exact hrel.symm
  have hv : IsAxialRepresentative G T .mean (RelativeAverage.oneC : Cfg[T]) (supportedConfigValue T Yf V) u :=
    ⟨hu, hfix, hAx2⟩
  have hu_eq : u = blockChainTransport T (supportedConfigValue T Yf V) :=
    funext fun x => axialRep_eq_blockChainTransport T _ hF u hv x
  rw [← hu_eq]
  exact hrel.symm

end RetainedSmallField
end CoreLean

end
