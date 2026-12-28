module

public import CoreLean.MinSums5
public import CoreLean.LAVIl

@[expose] public section

/-! # `prop:localised-action`(vi): the transformed pair satisfies (a)–(c)

BALABAN_CORE.tex, `prop:localised-action`(vi), proof of the invariance: "The transformed pair satisfies (a)–(c) with
the gauge field `U^w` and the transformed forms". For a gauge transformation `u` with values in `G`, the pair `q^u`
is `(e^{ia₀Ad_uA'}U^u, Ad_u𝐉)` on the bonds of `Y^♯`, since `u(x)e^{ia₀A'}u(x)⁻¹ = e^{ia₀Ad_{u(x)}A'}` (`expU_conj`);
the plaquettes and the currents of `U^u` are those of `U` conjugated by `u(x)` (`plaq_gauge`,
`current_gauge_of_mem_carrier`), the covariant derivatives and the Hölder quotients of the transformed forms are those
of the forms transformed (`Dfw_gauge`, `Ds2_gauge`, `D0_gauge`, `holderNormOn_gauge_unitary`), and `Ad_{u(x)}`
preserves the Hilbert–Schmidt and the operator norms (`hs_Ad`, `opNorm_Ad`). So (a)–(c) hold for the transformed data
with the same numbers `t`, `n'`, `γ₀`, and `layerChoice_nonempty` gives a datum of `q^u`.
* `retainedBaseFieldBounds_gauge`, `localSizeAt_gauge`, `layerChoice_gauge`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- `Ad_w` with `w ∈ G` preserves the norm of a family of matrices. -/
theorem pi_norm_Ad {G : GaugeGroup N} {ι : Type*} [Fintype ι] {w : Matˣ} (hw : w ∈ G.carrier) (f : ι → Mat) :
    ‖fun i => Ad w (f i)‖ = ‖f‖ := by
  have h : ∀ i, ‖Ad w (f i)‖₊ = ‖f i‖₊ := fun i => NNReal.eq (GaugeGroup.opNorm_Ad hw (f i))
  simp only [Pi.norm_def, h]

/-- **(a) is gauge invariant**: the plaquettes and the currents of `U^u` are those of `U` conjugated by `u(x) ∈ G`. -/
theorem retainedBaseFieldBounds_gauge {G : GaugeGroup N} {S : SeqDom} (hG : G.LieInput)
    {Z : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    {u : Site (SequenceAverages.N0 S) → Matˣ} (hu : ∀ x, u x ∈ G.carrier)
    (h : RetainedBaseFieldBounds (S := S) hG Z U α) : RetainedBaseFieldBounds (S := S) hG Z (U.gauge u) α := by
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' h6 => ?_⟩
  · have e : (((plaq (U.gauge u) μ ν x : Matˣ) : Mat) - 1) = Ad (u x) (((plaq U μ ν x : Matˣ) : Mat) - 1) := by
      rw [plaq_gauge]
      simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e, GaugeGroup.hs_Ad (hu x)]
    exact h1 μ ν x hP
  · rw [current_gauge_of_mem_carrier (a0 S : ℂ) hG U hu]
    show ‖Ad (u x) _‖ ≤ _
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact h2 μ x hx hx' h6

/-- **(b) is gauge covariant**, by `∇_{U^u}Ad_uA' = Ad_u∇_UA'`. -/
theorem formBoundOn_gauge {G : GaugeGroup N} {S : SeqDom} {X : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {A' : Form1 N (SequenceAverages.N0 S)} {n' : ℝ} {u : Site (SequenceAverages.N0 S) → Matˣ} (hu : ∀ x, u x ∈ G.carrier) (h : FormBoundOn S X U A' n') :
    FormBoundOn S X (U.gauge u) (AdF1 u A') n' := fun x hx => by
  have h1 : ‖fun μ => AdF1 u A' μ x‖ = ‖fun μ => A' μ x‖ := pi_norm_Ad (hu x) fun μ => A' μ x
  have h2 : ∀ q, ‖Transports.gradU (aC S) (U.gauge u) (AdF1 u A') q x‖ = ‖Transports.gradU (aC S) U A' q x‖ := fun q => by
    show ‖Dfw (aC S) (U.gauge u) q.1 (AdF0 u (A' q.2)) x‖ = _
    rw [Dfw_gauge]
    exact GaugeGroup.opNorm_Ad (hu x) _
  rw [h1]
  exact ⟨(h x hx).1, fun μ ν hP => by rw [h2]; exact (h x hx).2 μ ν hP⟩

open RetainedSmallField in
/-- **(c) is gauge covariant**: the sizes of the transformed forms at the transformed gauge field are those of the
forms. -/
theorem localSizeAt_gauge {G : GaugeGroup N} {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {βd γ₀ : ℝ} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    {u : Site (SequenceAverages.N0 S) → Matˣ} (hu : ∀ x, u x ∈ G.carrier) (h : LocalSizeAt X U βd γ₀ K ψ p) :
    LocalSizeAt X (U.gauge u) βd γ₀ (AdF2 u K) (AdF0 u ψ) (AdF1 u p) := by
  intro x hx
  have h := h x hx
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hun : ∀ z, ((u z : Matˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => G.unitary _ (hu z)
  refine ⟨fun μ ν hμν hP => ?_, ?_, ?_, ?_, fun μ hb => ?_⟩
  · show _ * ‖Ad (u x) (K μ ν x)‖ ≤ γ₀
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact h1 μ ν hμν hP
  · exact (congrArg (fun r => vectorBlockSpacing S x ^ 2 * r)
      (holderNormOn_gauge_unitary S.L (S.toDomSeq.sc x) U u hun βd (fun q : Fin 4 × Fin 4 => K q.1 q.2) _)).trans_le h2
  · show _ * ‖Ad (u x) (ψ x)‖ ≤ γ₀
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact h3
  · exact (congrArg (fun r => vectorBlockSpacing S x ^ 2 * r)
      (holderNormOn_gauge_unitary S.L (S.toDomSeq.sc x) U u hun βd (fun _ : Unit => ψ) _)).trans_le h4
  · show _ * ‖Ad (u x) (p μ x)‖ ≤ γ₀
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact h5 μ hb

open RetainedSmallField SequenceOperators in
/-- **The transformed pair has a datum** (see the module documentation). -/
theorem layerChoice_gauge (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl : ℝ, 0 < cdl ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
      (Y : Finset (Tor (ellT (TT).L (TT).mT))) {W : Set (Site (SequenceAverages.N0 S))}
      (hWn : SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
      (c : ℝ) (hc : (S.L : ℝ) ^ S.mM * (c + c) ≤ cdl)
      (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q)
      (u : Site (SequenceAverages.N0 S) → Matˣ) (hu : ∀ x, u x ∈ G.carrier),
      ∃ d' : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y (gaugePair S u q), d'.t = d.t ∧ d'.U = d.U.gauge u ∧
        d'.A' = AdF1 u d.A' ∧ d'.J = AdF1 u d.J ∧ d'.K = AdF2 u d.K ∧ d'.ψ = AdF0 u d.ψ ∧ d'.p = AdF1 u d.p := by
  obtain ⟨cdl, hcdl, hLC⟩ := layerChoice_nonempty G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y W hWn hYL c hc q d u hu
  -- the second entry at the interior bonds
  have hJ : ∀ μ x, IsInteriorBond S (fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) μ x →
      AdF1 u d.J μ x = Ds2 (aC S) (d.U.gauge u) (AdF2 u d.K) μ x + D0 (aC S) (d.U.gauge u) (AdF0 u d.ψ) μ x +
        AdF1 u d.p μ x := fun μ x hb' => by
    rw [Ds2_gauge, D0_gauge]
    show Ad (u x) (d.J μ x) = Ad (u x) (Ds2 (aC S) d.U d.K μ x) + Ad (u x) (D0 (aC S) d.U d.ψ μ x) + Ad (u x) (d.p μ x)
    rw [d.hJ μ x hb', Ad_add, Ad_add]
  -- the transformed pair is `(e^{ia₀Ad_uA'}U^u, Ad_u𝐉)` on the bonds of `Y^♯`
  have hq1 : ∀ b, (gaugePair S u q).1 b = expU ((Complex.I * aC S) • AdF1 u d.A' b.val.1 b.val.2) *
      (d.U.gauge u) b.val.1 b.val.2 := fun b => by
    have e1 : pairConfig S q b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), b.2⟩ := dite_eq_left b.2
    show (pairConfig S q).gauge u b.val.1 b.val.2 = _
    simp only [Config.gauge]
    rw [e1, d.hq1]
    show _ = expU ((Complex.I * aC S) • Ad (u b.val.2) (d.A' b.val.1 b.val.2)) * _
    rw [← Ad_smul, ← expU_conj]
    group
  have hq2 : ∀ b, (gaugePair S u q).2 b = AdF1 u d.J b.val.1 b.val.2 := fun b => by
    show Ad (u b.val.2) (formValue S (centreYc S n mw hmw' hC Y) q.2 b.val.1 b.val.2) = Ad (u b.val.2) (d.J b.val.1 b.val.2)
    unfold formValue
    rw [dif_pos b.2, ← d.hq2]
  exact hLC S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ hmn Y hWn hYL c hc (gaugePair S u q) d.t d.n' d.γ₀ d.ht
    d.hn' d.hγ₀ d.hsum (d.U.gauge u) (AdF1 u d.A') (AdF1 u d.J) (AdF2 u d.K) (AdF0 u d.ψ) (AdF1 u d.p)
    (fun μ x => G.carrier.mul_mem (G.carrier.mul_mem (hu x) (d.hU μ x)) (G.carrier.inv_mem (hu _)))
    (retainedBaseFieldBounds_gauge hG hu d.ha) (fun μ x => G.Ad_mem_lieC_of_mem (hu x) (d.hA'l μ x)) (formBoundOn_gauge hu d.hb)
    (fun μ ν x => G.Ad_mem_lieC_of_mem (hu x) (d.hKl μ ν x)) (fun x => G.Ad_mem_lieC_of_mem (hu x) (d.hψl x))
    (fun μ x => G.Ad_mem_lieC_of_mem (hu x) (d.hpl μ x))
    (fun μ ν x => by show Ad (u x) (d.K ν μ x) = -Ad (u x) (d.K μ ν x); rw [d.skew, Ad_neg]) hJ
    (localSizeAt_gauge hu d.hc) hq1 hq2

end RetainedUnit
end CoreLean

end
