module

public import CoreLean.WilsonLoop.Core.OperationThirdPoint
public import CoreLean.WilsonLoop.Core.OperationLinkReal
public import CoreLean.WilsonLoop.Core.OperationFirstFieldReal

/-!
# The frames at the real members and at real parameters

Core, `def:chain-entries`, `lem:second-entry`(i), `prop:membership-operation`: at the real members of the family of an argument near zero, and at all real parameters of the pieces, the transformations of the two frames of a stage have their values in `G`.

* `forSmall_source_le`: the size of the sources is small for small couplings.
* `forSmall_realFrames`: **the transformations of the frames are real**.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes PairConcrete RetainedSmallField SequenceIndex ParamExp Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The product of the block size `M` and a multiple of `ρ_{0,n}` is small for small couplings. -/
theorem forSmall_source_le {B : OperationBase G} (K : OperationConstants G B) (c₁ : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) (T : ThresholdData) {f : ℝ} (c ϖ : ℝ) (hf : 1 ≤ f) (h₁ : 1 / 2 < T.p₀) (h₂ : T.p₀ + 2 < T.q₀) (h₃ : T.q₁ = T.q₀) :
    ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), C.M * (c₁ * S.Φ.ρ.ρ₀ n) ≤ ϑ := by
  have hL₀ : (0 : ℝ) < B.L := by exact_mod_cast (by norm_num : 0 < 28).trans_le B.hL
  have hQ : 0 < (B.L : ℝ) ^ K.e * (|c₁| + 1) := mul_pos (pow_pos hL₀ _) (by positivity)
  have hδ : 0 < ϑ / ((B.L : ℝ) ^ K.e * (|c₁| + 1)) := div_pos hϑ hQ
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hδ 8).mono fun a C ⟨hpos, hsm, _⟩ n S ↦ ?_
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hM : (C.M : ℝ) = (B.L : ℝ) ^ K.e := by rw [CubeSystem.M, S.hCe, S.hCL, Nat.cast_pow]
  have hα₀ : 0 < a.α₀ n := (hpos n hn).2.2.2.2.1
  have hρ₀e : S.Φ.ρ.ρ₀ n = a.α₀ n / f := by
    rw [S.hρ]
    change a.α₀ (min n C.k) / f = a.α₀ n / f
    rw [min_eq_left hn]
  have hρ₀ : 0 < S.Φ.ρ.ρ₀ n := hρ₀e ▸ div_pos hα₀ (one_pos.trans_le hf)
  have hρ₀δ : S.Φ.ρ.ρ₀ n ≤ ϑ / ((B.L : ℝ) ^ K.e * (|c₁| + 1)) := (hρ₀e ▸ div_le_self hα₀.le hf : S.Φ.ρ.ρ₀ n ≤ a.α₀ n).trans (hsm n hn).2.2.2.1
  have q₁ : S.Φ.ρ.ρ₀ n * ((B.L : ℝ) ^ K.e * (|c₁| + 1)) ≤ ϑ := (le_div_iff₀ hQ).1 hρ₀δ
  have q₂ : c₁ * S.Φ.ρ.ρ₀ n ≤ (|c₁| + 1) * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hρ₀.le
  have q₃ : (B.L : ℝ) ^ K.e * (c₁ * S.Φ.ρ.ρ₀ n) ≤ (B.L : ℝ) ^ K.e * ((|c₁| + 1) * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left q₂ (pow_pos hL₀ _).le
  rw [hM]
  linarith only [q₁, q₃]

/-- **The transformations of the frames are real** (Core, `def:chain-entries`, `lem:second-entry`(i), `prop:membership-operation`): for small couplings, at the real members of the family of an argument near zero and at all real parameters of the pieces, the transformations of the first and of the second frame of every stage have their values in `G`. -/
theorem forSmall_realFrames [ConnectedSpace G.carrier] (B : OperationBase G) (ν : OperationConstants G B → LinkNumbers (N := N)) (Cs : OperationConstants G B → ℝ → ℝ) {b₀ : OperationConstants G B → ℝ} (hb₀ : ∀ K, 16 ≤ b₀ K) :
    ∃ (m₀ e₁ : ℕ) (ε₀ : ℝ) (Cr : OperationConstants G B → ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → e₁ ≤ K.e → K.nb.ε ≤ ε₀ → ∀ Cb : ℝ, 0 ≤ Cb → Cr K.sizeFree ≤ Cb →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
          (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (Λ : S.t.1.label.ChainDomains → S.StageLinks) (v : ℂ → S.A.TermPiecePoint) (t t₁ tΛ τ₀ : ℝ),
          S.AreLinkedPoints Cb (ν K.sizeFree) (b₀ K) t t₁ tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) 𝒟 Yp fc p Pz Fz Λ v →
          ∀ D ∈ 𝒟, ∀ᶠ x : ℝ in 𝓝 0, ∀ σ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), (∀ j i, (σ j i).im = 0) →
            (∀ w, ((v x).pieceFrames D σ).first.gauge w ∈ G.carrier) ∧ ∀ w, ((v x).pieceFrames D σ).second.gauge w ∈ G.carrier := by
  obtain ⟨m₂, e₂, ε₂, hε₂, H₄⟩ := forSmall_linkReal B ν Cs
  obtain ⟨Cr, H₅⟩ := forSmall_areBoxFieldsDefined B
  refine ⟨m₂, e₂, ε₂, Cr, hε₂, fun K hm he hε Cb hCb hCr T f c ϖ hf hc hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hb₁ : 1 ≤ b₀ K := (by norm_num : (1 : ℝ) ≤ 16).trans (hb₀ K)
  have hτ : 0 < 1 / (16 * c) := by positivity
  have G₄ := H₄ K hm he hε Cb hCb T f c ϖ hf h₁ h₂ h₃
  have G₅ := H₅ K Cb hCr T f c ϖ hf hϖ h₁ h₂ h₃
  have G₆ := forSmall_source_le K (Cs K.sourceFree Cb) (ν K.sizeFree).pos.2 T c ϖ hf h₁ h₂ h₃
  refine (((G₄.and G₅).and G₆).and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8)).mono fun a C hall n S 𝒟 Yp fc p Pz Fz Λ v t t₁ tΛ τ₀ hP D hD ↦ ?_
  obtain ⟨⟨⟨g₄, g₅⟩, g₆⟩, hpos, hsm, -, -, hRw⟩ := hall
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hR : 8 ≤ C.R n := hRw n hn
  have hρ₀ (i : ℕ) : 0 < S.Φ.ρ.ρ₀ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1 hf₀
  have hρ₁ (i : ℕ) : 0 < S.Φ.ρ.ρ₁ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.2 hf₀
  have hcρ : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have hρ₀' : S.Φ.ρ.ρ₀ n ≤ 1 / (16 * c) := by
      rw [S.hρ]
      exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
    have k₁ : c * S.Φ.ρ.ρ₀ n ≤ c * (1 / (16 * c)) := mul_le_mul_of_nonneg_left hρ₀' hc.le
    have k₂ : c * (1 / (16 * c)) = 1 / 16 := by field_simp
    linarith only [k₁, k₂]
  have hArg : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz := hP.argument
  have hX : p.X = C.toScales.toTorus ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)) := hArg.set
  have hval := hP.valid D hD
  have hvF (z : ℂ) : (v z).F = S.firstFrame Yp (Pz z) (Fz z) := hP.points.pair_eq z
  have hU (z : ℂ) : (v z).F.pairConfig = (Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm := by
    rw [hvF z, (S.pair_firstFrame Yp (Pz z) (Fz z)).1, Config.cast_cast, Config.cast_rfl]
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx₀ : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul]
    exact Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have hpoint : ∀ᶠ z in 𝓝 (((0 : ℝ) : ℂ) * Complex.I), ∀ s' ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
      S.IsLinkPoint fc D (ν K.sizeFree) (Λ D).m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨(Λ D).W z, (Λ D).form z, (Λ D).g₀ z⟩ ((Λ D).g₂ z) ((Λ D).𝔄 z) (v z) s' :=
    (hval.family.point 0 h0).mono fun z hz ↦ hz (v z) (hvF z) (hP.points.fields_eq z) (hP.points.first_eq z D hD)
  have hmemz : ∀ᶠ z in 𝓝 (((0 : ℝ) : ℂ) * Complex.I), S.IsMember .large Cb 𝒟 Yp fc (Pz z) (Fz z) := hArg.eventually_isMember hc hcρ (fun i _ ↦ hρ₀ i) (fun i _ ↦ hρ₁ i) h0
  filter_upwards [hval.family.real, hArg.real, hx₀.eventually hpoint, hx₀.eventually hmemz] with x hx hxr hxp hxm σ hσ hσr
  have hxu := hxp σ hσ
  have hpU : ∀ (μ : Fin 4) (w : Site C.size), (v x).F.pairConfig μ w ∈ G.carrier := fun μ w ↦ by
    rw [hU, Config.cast_apply_eq]
    exact (hxr.1 μ _).1
  have h₃' : ∀ (μ : Fin 4) (w : Site C.size), ((v x).outerPieceArguments D σ).form₃ μ w ∈ G.lie := fun μ w ↦ by
    obtain ⟨k₁, k₂⟩ := hxu.first 1 le_rfl hb₁
    rw [hvF x] at k₁ k₂
    have k₃ := S.firstField_mem_lie hArg.toIsArgumentChain hR (X := p.X) hX (p := Pz x) (F := Fz x) hxr.1 hxr.2 (g₅ n S 𝒟 Yp fc .large (Pz x) (Fz x) hxm) hD (s := σ) hσr k₁.of_shrink k₂ μ w
    rw [← hvF x] at k₃
    exact k₃
  obtain ⟨-, hk₃, -, h₂'⟩ := g₄ n S 𝒟 Yp fc hArg.toIsArgumentChain D hD (b₀ K) t tΛ τ₀ hb₁ hP.box_nonneg hP.base_le.1.le (Λ D).m hval.maps hval.first ((Λ D).W x) ((Λ D).form x) ((Λ D).𝔄 x) ((Λ D).g₀ x) ((Λ D).g₂ x) (v x) σ hxu hσr hpU (fun μ w ↦ (hx.1 μ w).2.1) (fun w ↦ (hx.2 w).1) (fun μ w ↦ (hx.1 μ w).2.2) h₃'
  obtain ⟨A', hA₁⟩ := hxu.firstArgument
  obtain ⟨-, -, -, -, -, k₆⟩ := hval.maps.secondMap.real ⟨(Λ D).W x, (Λ D).form x, (Λ D).g₀ x⟩ ((Λ D).g₂ x) ((Λ D).𝔄 x) ((v x).outerPieceArguments D σ) ⟨τ₀, _, A', hA₁, hxu.secondArgument, g₆ n S⟩ (fun b _ ↦ (hx.1 b.1 b.2).2.1) (fun w _ ↦ (hx.2 w).1) (fun w _ ↦ (hx.2 w).2)
    (fun b _ ↦ ⟨(hx.1 b.1 b.2).2.2, h₃' b.1 b.2⟩) (fun b _ ↦ h₂' b.1 b.2) _ _ rfl rfl
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [hxu.frame_gauge]
    exact hk₃ w
  · rw [(hP.points.second x D hD σ).gauge_eq]
    change (if w ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y then (Λ D).secondGauge D x ((v x).outerPieceArguments D σ) w * (S.t.1.label.secondFrameGauge (S.op n) S.ξ.treated D.Y₂ (Λ D).m.v w)⁻¹ else 1) ∈ G.carrier
    split_ifs with hw
    · exact G.carrier.mul_mem (k₆ w hw) (G.carrier.inv_mem (secondFrameGauge_mem hval.maps.boxes.gauge_mem w))
    · exact G.carrier.one_mem

end CoreLean.WilsonLoop

end
