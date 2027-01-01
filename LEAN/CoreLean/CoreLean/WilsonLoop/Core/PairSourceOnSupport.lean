module

public import CoreLean.WilsonLoop.Core.CutSourceRegion
public import CoreLean.WilsonLoop.Core.PairSourceHolomorphic
public import CoreLean.WilsonLoop.Core.SourceFieldAtOne

/-!
# The field with a source along a family of pairs which is holomorphic on the support of the walks

Core, `def:chain-entries`, `prop:parameter-field`(iii), (iv): the field reads the pair, the frame, and the source in the cubes of the walks only. A family of pairs need therefore be holomorphic only there.

* `DomainSeq.paramCubeSourceField_eq_of_walkCubes`: the field and the smallness of its data are the same for two frames, with one transformation, and two sources which agree in the cubes of the walks.
* `DomainSeq.exists_frames_of_pair_on_support`: **the frames of a family of pairs** (`DomainSeq.exists_frames_of_pair`) for pairs which are holomorphic on a set of sites which contains these cubes.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Lattices SeqDom PairConcrete SequenceIndex Transports WalkBridge WalkFamilies WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]

namespace DomainSeq

variable {C : CubeSystem} {e₁ R n : ℕ} {he : e₁ ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e₁ he R} {hn : n ≤ C.k} {κ : ℝ} {hG : G.LieInput} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}

/-- **The field with a source reads the frame and the source in the cubes of the walks** (Core, `prop:parameter-field`(iv), (vii)): let two frames with one transformation agree on a set `W_p` which contains the enlarged cubes of the walks, and two sources as well. If the data and one source are small in one frame, the data and the other source are small in the other, and the fields are equal. -/
theorem paramCubeSourceField_eq_of_walkCubes {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} {F F' : PairFrame N C.size} {𝔧 𝔧' : Form1 N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {Wp : Set (Site (SequenceAverages.N0 D.toSeqDom))}
    (hWp : ∀ q : WalkFamilies.Cube D.toSeqDom E.hM E.hR, (toDomainsDirichlet D.toSeqDom E.hM E.hR E.hD).InD q → ∀ r ≤ E.RW, enl q (r + 9) ⊆ Wp)
    (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀ s F' B) (hΦ : (F.toQuad D).EqOn (F'.toQuad D) Wp) (hk : F.gauge = F'.gauge)
    (h𝔧 : ∀ μ, ∀ x ∈ Wp, 𝔧 μ (x.cast D.size_eq_N0.symm) = 𝔧' μ (x.cast D.size_eq_N0.symm)) :
    (∀ a : ℝ, 0 ≤ a → D.IsSmallCubeSource E A₀ s F' a 𝔧' 𝔟 → D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟) ∧ (D.IsSmallCubeSource E A₀ s F' 1 𝔧' 𝔟 → D.paramCubeSourceField E A₀ s F 𝔧 𝔟 = D.paramCubeSourceField E A₀ s F' 𝔧' 𝔟) := by
  obtain ⟨Yc, hYc⟩ : ∃ Yc : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Yc = D.torusRegion A₀ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Finset (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), σ = D.torusCubes (CubeSystem.parameterCubes A₀ s) := ⟨_, rfl⟩
  have hd : E.IsDefinedAt Yc σ (D.torusParameters s) (F.toQuad D) := by rw [hYc, hσ]; exact h.isDefinedAt
  have hd' : E.IsDefinedAt Yc σ (D.torusParameters s) (F'.toQuad D) := by rw [hYc, hσ]; exact h'.isDefinedAt
  have hg : F.toGauge D = F'.toGauge D := funext fun x ↦ congrFun hk (x.cast D.size_eq_N0.symm)
  -- the sites of `Z(σ)` lie in the cubes of the walks
  have hZ (x : Site (SequenceAverages.N0 D.toSeqDom)) (hx : D.toSeqDom.ef x ∈ ZSigma E.hD C.eM n Yc σ) : x ∈ Wp := by
    obtain ⟨q, hq, -, hxq⟩ : ∃ q : WalkFamilies.Cube D.toSeqDom E.hM E.hR, (toDomainsDirichlet D.toSeqDom E.hM E.hR E.hD).InD q ∧ enl q 9 ⊆ YSigma (S := D.toSeqDom) C.eM n Yc σ ∧ x ∈ enl q 4 := ZSigma_site hx
    exact hWp q hq 0 (Nat.zero_le _) (enl_mono q (by norm_num) hxq)
  obtain ⟨P, hP⟩ : ∃ P : Form1 N (SequenceAverages.N0 D.toSeqDom), P = AdF1 (F'.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Form1 N (SequenceAverages.N0 D.toSeqDom), P' = AdF1 (F'.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧') := ⟨_, rfl⟩
  have hPP' (μ : Fin 4) (x : Site (SequenceAverages.N0 D.toSeqDom)) (hx : D.toSeqDom.ef x ∈ ZSigma E.hD C.eM n Yc σ) : P μ x = P' μ x := by
    rw [hP, hP']
    change Ad ((F'.toGauge D)⁻¹ x) (Form1.cast D.size_eq_N0 𝔧 μ x) = Ad ((F'.toGauge D)⁻¹ x) (Form1.cast D.size_eq_N0 𝔧' μ x)
    rw [Form1.cast_apply_eq, Form1.cast_apply_eq, h𝔧 μ x (hZ x hx)]
  have hf₁ : E.force Yc σ (D.torusParameters s) (F.toQuad D) P = E.force Yc σ (D.torusParameters s) (F'.toQuad D) P := ParameterFamilies.force_congr_of_enl_subset (Wp := Wp) hWp hd hd' hΦ
  have hf₂ : E.force Yc σ (D.torusParameters s) (F'.toQuad D) P = E.force Yc σ (D.torusParameters s) (F'.toQuad D) P' := E.force_congr_source hPP'
  have hnorm (A : WalkLocal.retainedTripleFineSpace hG (ZSigma E.hD C.eM n Yc σ)) : landauFieldNorm (F.toQuad D).U (fun _ ↦ 1) A.val ≤ landauFieldNorm (F'.toQuad D).U (fun _ ↦ 1) A.val := by
    have hA : formP (latSupport D.toSeqDom Wp) A.val = A.val := by
      funext μ x
      unfold formP
      split
      · rfl
      · next hx => exact (by_contra fun hne ↦ hx (ef_mem_latSupport.2 (hZ x (space_ne_zero_mem A (Ne.symm hne)))))
    have h₁ : landauFieldNorm (F.toQuad D).U (fun _ ↦ 1) (formP (latSupport D.toSeqDom Wp) A.val) ≤ landauFieldNorm (F'.toQuad D).U (fun _ ↦ 1) A.val :=
      landauFieldNorm_formP_le (hD := E.hD) (RW := E.RW) (C := latSupport D.toSeqDom Wp) (fun q hq r hr _ ↦ Or.inl fun _ hx ↦ ef_mem_latSupport.2 (hWp q hq r hr hx)) (fun x i hx hx' ↦ (hΦ.2.1 i x (ef_mem_latSupport.1 hx) (ef_mem_latSupport.1 hx')).1) A
    rwa [hA] at h₁
  have hsmall (a : ℝ) (ha : 0 ≤ a) (hs : E.IsSmallSource Yc σ (D.torusParameters s) (F'.toQuad D) a P' (ParameterFamilies.gaugeRow (F'.toGauge D)⁻¹ 𝔟)) : E.IsSmallSource Yc σ (D.torusParameters s) (F.toQuad D) a P (ParameterFamilies.gaugeRow (F'.toGauge D)⁻¹ 𝔟) := by
    refine ⟨hs.mem, le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (mul_nonneg ha (Real.exp_pos _).le)) hs.le⟩
    rw [hf₁, hf₂]
    exact hnorm _
  refine ⟨fun a ha hs ↦ ?_, fun hs ↦ ?_⟩
  · unfold IsSmallCubeSource at hs ⊢
    rw [← hYc, ← hσ, ← hP'] at hs
    rw [← hYc, ← hσ, hg, ← hP]
    exact hsmall a ha hs
  · unfold IsSmallCubeSource at hs
    rw [← hYc, ← hσ, ← hP'] at hs
    have hs₁ : E.IsSmallSource Yc σ (D.torusParameters s) (F.toQuad D) 1 P (ParameterFamilies.gaugeRow (F'.toGauge D)⁻¹ 𝔟) := hsmall 1 zero_le_one hs
    have hs₂ : E.IsSmallSource Yc σ (D.torusParameters s) (F'.toQuad D) 1 P (ParameterFamilies.gaugeRow (F'.toGauge D)⁻¹ 𝔟) := ⟨hs.mem, by rw [hf₂]; exact hs.le⟩
    have h₁ : E.sourceSolution Yc σ (D.torusParameters s) (F.toQuad D) P (ParameterFamilies.gaugeRow (F'.toGauge D)⁻¹ 𝔟) = E.sourceSolution Yc σ (D.torusParameters s) (F'.toQuad D) P (ParameterFamilies.gaugeRow (F'.toGauge D)⁻¹ 𝔟) :=
      ParameterFamilies.sourceSolution_congr_of_enl_subset (Wp := Wp) hWp hd hd' hΦ hs₁ hs₂
    have h₂ : E.sourceSolution Yc σ (D.torusParameters s) (F'.toQuad D) P (ParameterFamilies.gaugeRow (F'.toGauge D)⁻¹ 𝔟) = E.sourceSolution Yc σ (D.torusParameters s) (F'.toQuad D) P' (ParameterFamilies.gaugeRow (F'.toGauge D)⁻¹ 𝔟) := by
      rw [ParameterFamilies.sourceSolution, ParameterFamilies.sourceSolution, hf₂]
    rw [paramCubeSourceField, paramCubeSourceField, ← hYc, ← hσ, hg, ParameterFamilies.framedSourceSolution, ParameterFamilies.framedSourceSolution, ← hP, ← hP', h₁, h₂]

/-- **The field with a source along a family of pairs which is holomorphic on the support of the walks** (Core, `def:chain-entries`, `prop:parameter-field`(iii), (iv), (vii)): see `exists_frames_of_pair`. The configurations, the second entries, and the sources need be holomorphic at `e₀` only on a set `T` of sites which contains the enlarged cubes of the walks with the neighbours of their sites. -/
theorem exists_frames_of_pair_on_support [CompactSpace G.carrier] {Y M : Finset (C.pi n hn).Idx} {T : Finset (Site C.size)} {F₀ : PairFrame N C.size} {W : 𝓔 → Config N C.size} {k : 𝓔 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J 𝔧 : 𝓔 → Form1 N C.size} {𝔟 : 𝓔 → LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {e₀ : 𝓔} {a : ℝ} (ha : 2 ≤ a) (hc₁₂ : 0 < E.c₁₂) (hM : Y ∩ M ⊆ Cubes.shrink 1 Y)
    (hT : ∀ q : WalkFamilies.Cube D.toSeqDom E.hM E.hR, (toDomainsDirichlet D.toSeqDom E.hM E.hR E.hD).InD q → ∀ r ≤ E.RW, enl q (r + 9) ⊆ {x | siteNbhd {x.cast D.size_eq_N0.symm} 1 ⊆ T})
    (hdef : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsCubeFieldDefined E.shrink (Y ∩ M) s' F₀ (Cubes.shrink 1 Y))
    (h𝔟 : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsSmallCubeSource E (Y ∩ M) s' F₀ (2 * a) (𝔧 e₀) (𝔟 e₀))
    (hW₀ : W e₀ = F₀.config) (hk₀ : k e₀ = F₀.gauge) (hJ₀ : ∀ μ x, J e₀ μ x = F₀.pairEntry (C.spacing 0 : ℂ) μ x)
    (hWc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, W e μ x ∈ G.complexified) (hkc : ∀ᶠ e in 𝓝 e₀, ∀ x, k e x ∈ G.lieCStabilizer)
    (hJc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, J e μ x ∈ G.lieC)
    (h𝔟c : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites Y → 𝔟 e c ∈ G.lieC)
    (hWa : ∀ b ∈ bondsIn ((C.pi n hn).unionSites Y ∩ T), AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hka : ∀ x ∈ (C.pi n hn).unionSites Y, AnalyticAt ℂ (fun e ↦ (k e x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hJa : ∀ b ∈ innerBondsIn ((C.pi n hn).unionSites Y), siteNbhd {b.2} 1 ⊆ T → AnalyticAt ℂ (fun e ↦ J e b.1 b.2) e₀)
    (h𝔧a : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites Y, siteNbhd {x} 1 ⊆ T → AnalyticAt ℂ (fun e ↦ 𝔧 e μ x) e₀)
    (h𝔟a : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites Y → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    ∃ F : 𝓔 → PairFrame N C.size, F e₀ = F₀ ∧
      (∀ e, (F e).config = W e ∧ (F e).gauge = k e ∧ ∀ μ x, (F e).pairEntry (C.spacing 0 : ℂ) μ x = J e μ x) ∧
      (∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsCubeFieldDefined E (Y ∩ M) s' (F e) (Cubes.shrink 1 Y) ∧ D.IsSmallCubeSource E (Y ∩ M) s' (F e) a (𝔧 e) (𝔟 e)) ∧
      ∀ s₀ ∈ ball (0 : (C.pi n hn).Idx → ℂ) (Real.exp κ), ∀ μ x,
        AnalyticAt ℂ (fun q : ((C.pi n hn).Idx → ℂ) × 𝓔 ↦ D.paramCubeSourceField E (Y ∩ M) ((Cubes.shrink 1 Y).piecewise q.1 0) (F q.2) (𝔧 q.2) (𝔟 q.2) μ x) (s₀, e₀) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Finset (Site C.size), X = (C.pi n hn).unionSites Y := ⟨_, rfl⟩
  rw [← hX] at h𝔟c hWa hka hJa h𝔧a h𝔟a
  -- the pairs which are constant off `T`
  obtain ⟨W', hW'⟩ : ∃ W' : 𝓔 → Config N C.size, ∀ e ν y, W' e ν y = if (ν, y) ∈ bondsIn T then W e ν y else W e₀ ν y := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J' : 𝓔 → Form1 N C.size, ∀ e ν y, J' e ν y = if siteNbhd {y} 1 ⊆ T then J e ν y else J e₀ ν y := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨𝔧', h𝔧'⟩ : ∃ 𝔧' : 𝓔 → Form1 N C.size, ∀ e ν y, 𝔧' e ν y = if siteNbhd {y} 1 ⊆ T then 𝔧 e ν y else 𝔧 e₀ ν y := ⟨_, fun _ _ _ ↦ rfl⟩
  have hW'₀ : W' e₀ = W e₀ := funext fun ν ↦ funext fun y ↦ by rw [hW', ite_self]
  have hJ'₀ : J' e₀ = J e₀ := funext fun ν ↦ funext fun y ↦ by rw [hJ', ite_self]
  have h𝔧'₀ : 𝔧' e₀ = 𝔧 e₀ := funext fun ν ↦ funext fun y ↦ by rw [h𝔧', ite_self]
  obtain ⟨F', hF'₀, hF', hF'd, hF'a⟩ : ∃ F' : 𝓔 → PairFrame N C.size, F' e₀ = F₀ ∧
      (∀ e, (F' e).config = W' e ∧ (F' e).gauge = k e ∧ ∀ μ x, (F' e).pairEntry (C.spacing 0 : ℂ) μ x = J' e μ x) ∧
      (∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsCubeFieldDefined E (Y ∩ M) s' (F' e) (Cubes.shrink 1 Y) ∧ D.IsSmallCubeSource E (Y ∩ M) s' (F' e) a (𝔧' e) (𝔟 e)) ∧
      ∀ s₀ ∈ ball (0 : (C.pi n hn).Idx → ℂ) (Real.exp κ), ∀ μ x,
        AnalyticAt ℂ (fun q : ((C.pi n hn).Idx → ℂ) × 𝓔 ↦ D.paramCubeSourceField E (Y ∩ M) ((Cubes.shrink 1 Y).piecewise q.1 0) (F' q.2) (𝔧' q.2) (𝔟 q.2) μ x) (s₀, e₀) := by
    refine exists_frames_of_pair (E := E) (Y := Y) (M := M) (F₀ := F₀) (W := W') (k := k) (J := J') (𝔧 := 𝔧') (𝔟 := 𝔟) (e₀ := e₀) (a := a) ha hc₁₂ hM hdef (by rw [h𝔧'₀]; exact h𝔟) (hW'₀.trans hW₀) hk₀ (by rw [hJ'₀]; exact hJ₀) ?_ hkc ?_ (by rw [← hX]; exact h𝔟c) ?_ (by rw [← hX]; exact hka) ?_ ?_ (by rw [← hX]; exact h𝔟a)
    · filter_upwards [hWc] with e h ν y
      rw [hW']
      split_ifs
      · exact h ν y
      · exact hWc.self_of_nhds ν y
    · filter_upwards [hJc] with e h ν y
      rw [hJ']
      split_ifs
      · exact h ν y
      · exact hJc.self_of_nhds ν y
    · rw [← hX]
      intro b hb
      simp only [hW']
      split_ifs with hbT
      · obtain ⟨h₁, h₂⟩ : b.2 ∈ X ∧ b.2 + unit _ b.1 ∈ X := mem_bondsIn.1 hb
        obtain ⟨h₃, h₄⟩ : b.2 ∈ T ∧ b.2 + unit _ b.1 ∈ T := mem_bondsIn.1 hbT
        exact hWa b (mem_bondsIn.2 ⟨mem_inter.2 ⟨h₁, h₃⟩, mem_inter.2 ⟨h₂, h₄⟩⟩)
      · exact analyticAt_const
    · rw [← hX]
      intro b hb
      simp only [hJ']
      split_ifs with hbT
      · exact hJa b hb hbT
      · exact analyticAt_const
    · rw [← hX]
      intro ν y hy
      simp only [h𝔧']
      split_ifs with hyT
      · exact h𝔧a ν y hy hyT
      · exact analyticAt_const
  -- the frames of the pairs, with the forms `K` and `ψ` of these frames
  obtain ⟨p', hp'⟩ : ∃ p' : 𝓔 → Form1 N C.size, ∀ e ν y, p' e ν y = Ad (k e y)⁻¹ (J e ν y) - (Ds2 (C.spacing 0 : ℂ) (W e) (F' e).K ν y + D0 (C.spacing 0 : ℂ) (W e) (F' e).ψ ν y) := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : 𝓔 → PairFrame N C.size, ∀ e, F e = ⟨W e, (F' e).K, (F' e).ψ, p' e, k e⟩ := ⟨_, fun _ ↦ rfl⟩
  -- where the pairs agree next to a site, the remainders agree
  have hpp (e : 𝓔) (ν : Fin 4) (y : Site C.size) (hWe : EqOnBondsIn (siteNbhd {y} 1) (W e) (W' e)) (hJe : J e ν y = J' e ν y) : p' e ν y = (F' e).p ν y := by
    obtain ⟨hc, hg, hen⟩ : (F' e).config = W' e ∧ (F' e).gauge = k e ∧ ∀ μ x, (F' e).pairEntry (C.spacing 0 : ℂ) μ x = J' e μ x := hF' e
    have h₁ : Ad ((F' e).gauge y) (Ds2 (C.spacing 0 : ℂ) (F' e).config (F' e).K ν y + D0 (C.spacing 0 : ℂ) (F' e).config (F' e).ψ ν y + (F' e).p ν y) = J' e ν y := hen ν y
    have hin : (ν, y) ∈ innerBondsIn (siteNbhd {y} 1) := mk_mem_innerBondsIn_siteNbhd (mem_singleton_self y) ν
    have h₂ : Ds2 (C.spacing 0 : ℂ) (W e) (F' e).K ν y = Ds2 (C.spacing 0 : ℂ) (W' e) (F' e).K ν y := Ds2_congr (X := siteNbhd {y} 1) (U := W e) (U' := W' e) (C.spacing 0 : ℂ) hWe (F' e).K (b := (ν, y)) hin
    have h₃ : D0 (C.spacing 0 : ℂ) (W e) (F' e).ψ ν y = D0 (C.spacing 0 : ℂ) (W' e) (F' e).ψ ν y := D0_congr (X := siteNbhd {y} 1) (U := W e) (U' := W' e) (C.spacing 0 : ℂ) hWe (F' e).ψ (b := (ν, y)) (innerBondsIn_subset_bondsIn _ hin)
    rw [hp', hJe, ← h₁, h₂, h₃, hc, hg, Ad_inv_Ad]
    abel
  have hT' (e : 𝓔) (y : Site C.size) (hy : siteNbhd {y} 1 ⊆ T) (ν : Fin 4) : EqOnBondsIn (siteNbhd {y} 1) (W e) (W' e) ∧ J e ν y = J' e ν y := by
    refine ⟨fun b hb ↦ ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ : b.2 ∈ siteNbhd {y} 1 ∧ b.2 + unit _ b.1 ∈ siteNbhd {y} 1 := mem_bondsIn.1 hb
      rw [hW', ite_eq_left (show (b.1, b.2) ∈ bondsIn T from mem_bondsIn.2 ⟨hy h₁, hy h₂⟩)]
    · rw [hJ', ite_eq_left hy]
  obtain ⟨Wp, hWp⟩ : ∃ Wp : Set (Site (SequenceAverages.N0 D.toSeqDom)), Wp = {x | siteNbhd {x.cast D.size_eq_N0.symm} 1 ⊆ T} := ⟨_, rfl⟩
  rw [← hWp] at hT
  have hΦ (e : 𝓔) : ((F e).toQuad D).EqOn ((F' e).toQuad D) Wp := by
    refine ⟨fun y _ ↦ ?_, fun ν y hy hy' ↦ ⟨?_, ?_⟩, fun ν ρ y _ _ _ _ ↦ ?_⟩
    · rw [hF]
      rfl
    · rw [hWp] at hy hy'
      have h₁ : y.cast D.size_eq_N0.symm ∈ T := hy (subset_siteNbhd _ _ (mem_singleton_self _))
      have h₂ : y.cast D.size_eq_N0.symm + unit _ ν ∈ T := by
        rw [← Site.cast_add_unit]
        exact hy' (subset_siteNbhd _ _ (mem_singleton_self _))
      change (F e).config.cast D.size_eq_N0 ν y = (F' e).config.cast D.size_eq_N0 ν y
      rw [Config.cast_apply_eq, Config.cast_apply_eq, (hF' e).1, hF, hW', ite_eq_left (show (ν, y.cast D.size_eq_N0.symm) ∈ bondsIn T from mem_bondsIn.2 ⟨h₁, h₂⟩)]
    · rw [hWp] at hy
      change Form1.cast D.size_eq_N0 (F e).p ν y = Form1.cast D.size_eq_N0 (F' e).p ν y
      obtain ⟨h₁, h₂⟩ : EqOnBondsIn (siteNbhd {y.cast D.size_eq_N0.symm} 1) (W e) (W' e) ∧ J e ν (y.cast D.size_eq_N0.symm) = J' e ν (y.cast D.size_eq_N0.symm) := hT' e (y.cast D.size_eq_N0.symm) hy ν
      rw [Form1.cast_apply_eq, Form1.cast_apply_eq, hF]
      exact hpp e ν (y.cast D.size_eq_N0.symm) h₁ h₂
    · rw [hF]
      rfl
  have hgg (e : 𝓔) : (F e).gauge = (F' e).gauge := by rw [(hF' e).2.1, hF]
  have h𝔧𝔧 (e : 𝓔) (ν : Fin 4) (y : Site (SequenceAverages.N0 D.toSeqDom)) (hy : y ∈ Wp) : 𝔧 e ν (y.cast D.size_eq_N0.symm) = 𝔧' e ν (y.cast D.size_eq_N0.symm) := by
    rw [hWp] at hy
    rw [h𝔧', ite_eq_left (show siteNbhd {y.cast D.size_eq_N0.symm} 1 ⊆ T from hy)]
  -- the fields are defined in these frames
  have hdefF : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsCubeFieldDefined E (Y ∩ M) s' (F e) (Cubes.shrink 1 Y) := by
    filter_upwards [hF'd, hWc, hkc, hJc] with e hd hW hk hJ s' hs'
    have h₀ : D.IsCubeFieldDefined E (Y ∩ M) s' (F' e) (Cubes.shrink 1 Y) := (hd s' hs').1
    have hadm := WalkFamilies.admissible_QXT_eqOn_cubes (Φ' := (F e).toQuad D) (W' := Wp) G E.ccube E.cE E.RX E.γ E.β h₀.adm (hΦ e) fun q r hq hr _ ↦ hT q hq r hr
    rw [hF] at hadm ⊢
    refine { parameters := hs', K_mem := h₀.K_mem, ψ_mem := h₀.ψ_mem, p_mem := fun ν y ↦ ?_, skew := h₀.skew, adm := hadm }
    change p' e ν y ∈ G.lieC
    rw [hp']
    exact (G.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (G.lieCStabilizer.inv_mem (hk y)) (hJ ν y))
      ((G.lieCSubmodule hG).add_mem (Ds2_mem (C.spacing 0 : ℂ) hG hW h₀.K_mem ν y) (D0_mem hG hW h₀.ψ_mem ν y))
  have ha₀ : 0 ≤ a := by linarith only [ha]
  refine ⟨F, ?_, fun e ↦ ?_, ?_, fun s₀ hs₀ μ x ↦ ?_⟩
  · have h₁ : p' e₀ = (F' e₀).p := funext fun ν ↦ funext fun y ↦ hpp e₀ ν y (fun b _ ↦ by rw [hW'₀]) (by rw [hJ'₀])
    rw [hF, h₁, hF'₀, hW₀, hk₀]
  · rw [hF]
    refine ⟨rfl, rfl, fun ν y ↦ ?_⟩
    change Ad (k e y) (Ds2 (C.spacing 0 : ℂ) (W e) (F' e).K ν y + D0 (C.spacing 0 : ℂ) (W e) (F' e).ψ ν y + p' e ν y) = J e ν y
    rw [hp', add_sub_cancel, ← Ad_mul, mul_inv_cancel, Ad_one]
  · filter_upwards [hdefF, hF'd] with e h₁ h₂ s' hs'
    exact ⟨h₁ s' hs', (paramCubeSourceField_eq_of_walkCubes (E := E) (F := F e) (F' := F' e) (𝔧 := 𝔧 e) (𝔧' := 𝔧' e) (𝔟 := 𝔟 e) (Wp := Wp) hT (h₁ s' hs') (h₂ s' hs').1 (hΦ e) (hgg e) (h𝔧𝔧 e)).1 a ha₀ (h₂ s' hs').2⟩
  · refine (hF'a s₀ hs₀ μ x).congr ?_
    have hball : ∀ᶠ q : ((C.pi n hn).Idx → ℂ) × 𝓔 in 𝓝 (s₀, e₀), q.1 ∈ ball (0 : (C.pi n hn).Idx → ℂ) (Real.exp κ) := (continuous_fst.tendsto (s₀, e₀)).eventually (isOpen_ball.mem_nhds hs₀)
    filter_upwards [hball, (continuous_snd.tendsto (s₀, e₀)).eventually hdefF, (continuous_snd.tendsto (s₀, e₀)).eventually hF'd] with q hq h₁ h₂
    have hpar : CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) ((Cubes.shrink 1 Y).piecewise q.1 0) := by
      refine ⟨fun i hi _ ↦ Finset.piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
      by_cases hi : i ∈ Cubes.shrink 1 Y
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
        exact (norm_le_pi_norm q.1 i).trans_lt (mem_ball_zero_iff.1 hq)
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Pi.zero_apply, norm_zero]
        exact Real.exp_pos κ
    have hs : D.IsSmallCubeSource E (Y ∩ M) ((Cubes.shrink 1 Y).piecewise q.1 0) (F' q.2) 1 (𝔧' q.2) (𝔟 q.2) := by
      refine ⟨(h₂ _ hpar).2.mem, le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ha]) (Real.exp_pos _).le) ?_) (h₂ _ hpar).2.le⟩
      exact add_nonneg (retainedTripleSetLayerNorm_nonneg _ (fun _ ↦ 1) (fun _ ↦ zero_le_one) _) (landauFieldNorm_nonneg _ (fun _ ↦ 1) (fun _ ↦ zero_le_one) _)
    exact congrFun (congrFun ((paramCubeSourceField_eq_of_walkCubes (E := E) (F := F q.2) (F' := F' q.2) (𝔧 := 𝔧 q.2) (𝔧' := 𝔧' q.2) (𝔟 := 𝔟 q.2) (Wp := Wp) hT (h₁ _ hpar) (h₂ _ hpar).1 (hΦ q.2) (hgg q.2) (h𝔧𝔧 q.2)).2 hs).symm μ) x

end DomainSeq

end CoreLean.WilsonLoop

end
