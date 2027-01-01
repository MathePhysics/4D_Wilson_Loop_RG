module

public import CoreLean.WilsonLoop.Core.CubeSourceHolomorphic
public import CoreLean.WilsonLoop.Core.PairFieldHolomorphic

/-!
# The field with a source along a holomorphic family of pairs

Core, `def:chain-entries`, `prop:parameter-field`(iii), (iv), (vii), for the third field of the chain: the pair, the transformation of its frame, the data, and the source depend holomorphically on a point `e` of a complex normed space, and the pair has at `e₀` a frame in which the field is defined with small data and a small source.

* `DomainSeq.exists_frames_of_pair`: **the pairs near `e₀` have frames in which the field is defined with small data and a small source, for all parameters at once, and the field is holomorphic in the parameters and in `e` together**.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex

namespace DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
  {C : CubeSystem} {e₁ R n : ℕ} {he : e₁ ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e₁ he R} {hn : n ≤ C.k} {κ : ℝ} {hG : G.LieInput} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}

/-- **The field with a source along a holomorphic family of pairs** (Core, `def:chain-entries`, `prop:parameter-field`(iii), (iv), (vii)): let `W e` and `k e` be the configurations and the transformations of frames and `J e` the second entries of the pairs, holomorphic at `e₀` on the cubes of `Y`, as are the data and the source. At `e₀` let `F₀` be a frame of this pair in which the field is defined for all parameters on the cubes of `Y⁻`, for the smaller local domains, with data and a source which are small with the factor `2a`, where `a ≥ 2`. Then the pairs have frames with the same configurations and transformations, equal to `F₀` at `e₀`, in which near `e₀` the field is defined for all parameters with data and a source which are small with the factor `a`, and in which the field is holomorphic in the parameters and in `e` together. Their forms `K` and `ψ` are those of `F₀`. -/
theorem exists_frames_of_pair [CompactSpace G.carrier] {Y M : Finset (C.pi n hn).Idx} {F₀ : PairFrame N C.size} {W : 𝓔 → Config N C.size} {k : 𝓔 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J 𝔧 : 𝓔 → Form1 N C.size} {𝔟 : 𝓔 → LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {e₀ : 𝓔} {a : ℝ} (ha : 2 ≤ a) (hc₁₂ : 0 < E.c₁₂) (hM : Y ∩ M ⊆ Cubes.shrink 1 Y)
    (hdef : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsCubeFieldDefined E.shrink (Y ∩ M) s' F₀ (Cubes.shrink 1 Y))
    (h𝔟 : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsSmallCubeSource E (Y ∩ M) s' F₀ (2 * a) (𝔧 e₀) (𝔟 e₀))
    (hW₀ : W e₀ = F₀.config) (hk₀ : k e₀ = F₀.gauge) (hJ₀ : ∀ μ x, J e₀ μ x = F₀.pairEntry (C.spacing 0 : ℂ) μ x)
    (hWc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, W e μ x ∈ G.complexified) (hkc : ∀ᶠ e in 𝓝 e₀, ∀ x, k e x ∈ G.lieCStabilizer)
    (hJc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, J e μ x ∈ G.lieC)
    (h𝔟c : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites Y → 𝔟 e c ∈ G.lieC)
    (hWa : ∀ b ∈ bondsIn ((C.pi n hn).unionSites Y), AnalyticAt ℂ (fun e ↦ (W e b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hka : ∀ x ∈ (C.pi n hn).unionSites Y, AnalyticAt ℂ (fun e ↦ (k e x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hJa : ∀ b ∈ innerBondsIn ((C.pi n hn).unionSites Y), AnalyticAt ℂ (fun e ↦ J e b.1 b.2) e₀)
    (h𝔧a : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites Y, AnalyticAt ℂ (fun e ↦ 𝔧 e μ x) e₀)
    (h𝔟a : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites Y → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    ∃ F : 𝓔 → PairFrame N C.size, F e₀ = F₀ ∧
      (∀ e, (F e).config = W e ∧ (F e).gauge = k e ∧ ∀ μ x, (F e).pairEntry (C.spacing 0 : ℂ) μ x = J e μ x) ∧
      (∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsCubeFieldDefined E (Y ∩ M) s' (F e) (Cubes.shrink 1 Y) ∧ D.IsSmallCubeSource E (Y ∩ M) s' (F e) a (𝔧 e) (𝔟 e)) ∧
      ∀ s₀ ∈ ball (0 : (C.pi n hn).Idx → ℂ) (Real.exp κ), ∀ μ x,
        AnalyticAt ℂ (fun q : ((C.pi n hn).Idx → ℂ) × 𝓔 ↦ D.paramCubeSourceField E (Y ∩ M) ((Cubes.shrink 1 Y).piecewise q.1 0) (F q.2) (𝔧 q.2) (𝔟 q.2) μ x) (s₀, e₀) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Finset (Site C.size), X = (C.pi n hn).unionSites Y := ⟨_, rfl⟩
  have hAB : (Y ∩ M) ∪ Cubes.shrink 1 Y ⊆ Cubes.shrink 1 Y := union_subset hM (Finset.Subset.refl _)
  have hsub {y : Site C.size} (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) : y ∈ (C.pi n hn).unionSites (Cubes.shrink 1 Y) := CubeGrid.unionSites_mono hAB hy
  have hsub' {y : Site C.size} (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) : y ∈ X := hX ▸ CubeGrid.unionSites_mono (Cubes.shrink_subset 1 Y) (hsub hy)
  have hin {y : Site C.size} (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) (ν : Fin 4) : (ν, y) ∈ innerBondsIn X := hX ▸ CubeGrid.mk_mem_innerBondsIn_of_shrink (hsub hy) ν
  rw [← hX] at h𝔟c hWa hka hJa h𝔧a h𝔟a
  -- the second entry in the frame, and the remainder for the forms of `F₀`
  obtain ⟨j, hj⟩ : ∃ j : 𝓔 → Form1 N C.size, j = fun e ν y ↦ Ad (k e y)⁻¹ (J e ν y) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : 𝓔 → Form1 N C.size, d = fun e ν y ↦ Ds2 (C.spacing 0 : ℂ) (W e) F₀.K ν y + D0 (C.spacing 0 : ℂ) (W e) F₀.ψ ν y := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : 𝓔 → Form1 N C.size, p' = fun e ν y ↦ j e ν y - d e ν y := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : 𝓔 → PairFrame N C.size, F = fun e ↦ ⟨W e, F₀.K, F₀.ψ, p' e, k e⟩ := ⟨_, rfl⟩
  have hp₀ : p' e₀ = F₀.p := by
    funext ν y
    have h₁ : J e₀ ν y = Ad (F₀.gauge y) (Ds2 (C.spacing 0 : ℂ) F₀.config F₀.K ν y + D0 (C.spacing 0 : ℂ) F₀.config F₀.ψ ν y + F₀.p ν y) := hJ₀ ν y
    rw [hp', hj, hd]
    beta_reduce
    rw [h₁, hk₀, hW₀, Ad_inv_Ad]
    abel
  have hF₀ : F e₀ = F₀ := by
    rw [hF]
    beta_reduce
    rw [hp₀, hk₀, hW₀]
  have h0 : CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) (0 : (C.pi n hn).Idx → ℂ) := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]; exact Real.exp_pos κ⟩
  have h₀ : D.IsCubeFieldDefined E.shrink (Y ∩ M) (0 : (C.pi n hn).Idx → ℂ) F₀ (Cubes.shrink 1 Y) := hdef 0 h0
  have hlie : ∀ᶠ e in 𝓝 e₀, (∀ ν ρ y, (F e).K ν ρ y ∈ G.lieC ∧ (F e).K ν ρ y = -(F e).K ρ ν y) ∧ (∀ y, (F e).ψ y ∈ G.lieC) ∧ ∀ ν y, (F e).p ν y ∈ G.lieC := by
    filter_upwards [hWc, hkc, hJc] with e hW hk hJ
    rw [hF]
    refine ⟨fun ν ρ y ↦ ⟨h₀.K_mem ν ρ y, h₀.skew ν ρ y⟩, h₀.ψ_mem, fun ν y ↦ ?_⟩
    change p' e ν y ∈ G.lieC
    rw [hp', hj, hd]
    exact (G.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (G.lieCStabilizer.inv_mem (hk y)) (hJ ν y))
      ((G.lieCSubmodule hG).add_mem (Ds2_mem (C.spacing 0 : ℂ) hG hW h₀.K_mem ν y) (D0_mem hG hW h₀.ψ_mem ν y))
  -- the remainder is holomorphic
  have hpa (ν : Fin 4) (y : Site C.size) (hb : (ν, y) ∈ innerBondsIn X) : AnalyticAt ℂ (fun e ↦ p' e ν y) e₀ := by
    have hyX : y ∈ X := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
    have hja : AnalyticAt ℂ (fun e ↦ j e ν y) e₀ := by
      rw [hj]
      exact analyticAt_Ad_inv (k := fun e ↦ k e y) (X := fun e ↦ J e ν y) (hka y hyX) (hJa (ν, y) hb)
    -- the configuration on the bonds of `X`, continued by `1`
    obtain ⟨V, hV⟩ : ∃ V : 𝓔 → Config N C.size, V = fun e ρ z ↦ if (ρ, z) ∈ bondsIn X then W e ρ z else 1 := ⟨_, rfl⟩
    have hVX (e : 𝓔) : EqOnBondsIn X (W e) (V e) := fun b hb' ↦ by rw [hV]; exact (ite_eq_left hb').symm
    have hVa (ρ : Fin 4) (z : Site C.size) : AnalyticAt ℂ (fun e ↦ (V e ρ z : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
      rw [hV]
      by_cases h : (ρ, z) ∈ bondsIn X
      · simp only [h, ↓reduceIte]
        exact hWa (ρ, z) h
      · simp only [h, ↓reduceIte]
        exact analyticAt_const
    have hda : AnalyticAt ℂ (fun e ↦ d e ν y) e₀ := by
      have h₁ : AnalyticAt ℂ (fun e ↦ Ds2 (C.spacing 0 : ℂ) (V e) F₀.K ν y) e₀ := analyticAt_Ds2 (U := V) (K := fun _ ↦ F₀.K) hVa (fun _ _ _ ↦ analyticAt_const) ν y
      have h₂ : AnalyticAt ℂ (fun e ↦ D0 (C.spacing 0 : ℂ) (V e) F₀.ψ ν y) e₀ := analyticAt_D0 (U := V) (ψ := fun _ ↦ F₀.ψ) (hVa ν y) fun _ ↦ analyticAt_const
      refine (h₁.add h₂).congr (.of_forall fun e ↦ ?_)
      rw [hd]
      exact congrArg₂ (· + ·) (Ds2_congr (C.spacing 0 : ℂ) (hVX e) F₀.K hb).symm (D0_congr (C.spacing 0 : ℂ) (hVX e) F₀.ψ (innerBondsIn_subset_bondsIn X hb)).symm
    refine (hja.sub hda).congr (.of_forall fun e ↦ ?_)
    rw [hp']
    rfl
  -- the hypotheses on the cubes of `Y⁻`
  have hWc' : ∀ᶠ e in 𝓝 e₀, ∀ ν y, y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y) → (F e).config ν y ∈ G.complexified := by
    rw [hF]
    exact hWc.mono fun e he ν y _ ↦ he ν y
  have hWa' (ν : Fin 4) (y : Site C.size) (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) (hy' : y + unit _ ν ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) : AnalyticAt ℂ (fun e ↦ ((F e).config ν y : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
    rw [hF]
    exact hWa (ν, y) (mem_bondsIn.2 ⟨hsub' hy, hsub' hy'⟩)
  have hKa' (ν ρ : Fin 4) (y : Site C.size) : AnalyticAt ℂ (fun e ↦ (F e).K ν ρ y) e₀ := by
    rw [hF]
    exact analyticAt_const
  have hψa' (y : Site C.size) : AnalyticAt ℂ (fun e ↦ (F e).ψ y) e₀ := by
    rw [hF]
    exact analyticAt_const
  have hpa' (ν : Fin 4) (y : Site C.size) (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) : AnalyticAt ℂ (fun e ↦ (F e).p ν y) e₀ := by
    rw [hF]
    exact hpa ν y (hin hy ν)
  have hka' (y : Site C.size) (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) : AnalyticAt ℂ (fun e ↦ ((F e).gauge y : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
    rw [hF]
    exact hka y (hsub' hy)
  have hmem : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y) → ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e) c ∈ G.lieC := by
    filter_upwards [hkc, h𝔟c] with e hk hb c hc
    have hcX : (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ X := hsub' hc
    have h₁ : ((F e).toGauge D)⁻¹ (BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c) ∈ G.lieCStabilizer := by
      have h₂ : (F e).gauge ((C.cells c.scale c.2.1).centre (D.lbondSite c)) ∈ G.lieCStabilizer := by
        rw [hF]
        exact hk _
      rw [D.initialFine_eq_cast_levelEmbedding c, Pi.inv_apply]
      refine G.lieCStabilizer.inv_mem ?_
      change (F e).gauge (Site.cast D.size_eq_N0.symm (Site.cast D.size_eq_N0 _)) ∈ G.lieCStabilizer
      rw [Site.cast_cast, Site.cast_rfl]
      exact h₂
    exact GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer h₁ (hb c hcX)
  have hdef' : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsCubeFieldDefined E (Y ∩ M) s' (F e) (Cubes.shrink 1 Y) :=
    eventually_isCubeFieldDefined (F := F) (by rw [hF₀]; exact hdef) hlie hWc' hWa' (fun ν ρ y _ _ _ _ ↦ hKa' ν ρ y) (fun y _ ↦ hψa' y) fun ν y hy _ ↦ hpa' ν y hy
  have hsm : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsSmallCubeSource E (Y ∩ M) s' (F e) a (𝔧 e) (𝔟 e) :=
    eventually_isSmallCubeSource (F := F) (𝔧 := 𝔧) (𝔟 := 𝔟) hc₁₂ (two_pos.trans_le ha) hdef' (by rw [hF₀]; exact h𝔟) hmem hWc' hWa' (fun ν ρ y _ _ _ _ ↦ hKa' ν ρ y) (fun y _ ↦ hψa' y) (fun ν y hy _ ↦ hpa' ν y hy) hka' (fun μ x hx ↦ h𝔧a μ x (hsub' hx)) fun c hc ↦ h𝔟a c (hsub' hc)
  refine ⟨F, hF₀, fun e ↦ ?_, hdef'.and hsm |>.mono fun e he s' hs' ↦ ⟨he.1 s' hs', he.2 s' hs'⟩, fun s₀ hs₀ μ x ↦ ?_⟩
  · refine ⟨by rw [hF], by rw [hF], fun ν y ↦ ?_⟩
    have h₁ : SecondEntryForms.secondEntry ⟨(F e).K, (F e).ψ, (F e).p⟩ (C.spacing 0 : ℂ) (F e).config ν y = j e ν y := by
      have h₂ : p' e ν y = j e ν y - d e ν y := by rw [hp']
      have h₃ : SecondEntryForms.secondEntry ⟨(F e).K, (F e).ψ, (F e).p⟩ (C.spacing 0 : ℂ) (F e).config ν y = d e ν y + p' e ν y := by rw [hF, hd]; rfl
      rw [h₃, h₂]
      abel
    change Ad ((F e).gauge y) (SecondEntryForms.secondEntry ⟨(F e).K, (F e).ψ, (F e).p⟩ (C.spacing 0 : ℂ) (F e).config ν y) = J e ν y
    rw [h₁, hj, hF]
    change Ad (k e y) (Ad (k e y)⁻¹ (J e ν y)) = J e ν y
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  · -- the parameters and the point together
    have hpr {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {f : 𝓔 → Z} (hf : AnalyticAt ℂ f e₀) : AnalyticAt ℂ (fun q : ((C.pi n hn).Idx → ℂ) × 𝓔 ↦ f q.2) (s₀, e₀) :=
      AnalyticAt.comp_of_eq (g := f) (f := fun q : ((C.pi n hn).Idx → ℂ) × 𝓔 ↦ q.2) (x := (s₀, e₀)) (y := e₀) hf analyticAt_snd rfl
    have hev {p : 𝓔 → Prop} (hp : ∀ᶠ e in 𝓝 e₀, p e) : ∀ᶠ q : ((C.pi n hn).Idx → ℂ) × 𝓔 in 𝓝 (s₀, e₀), p q.2 := (continuous_snd.tendsto (s₀, e₀)).eventually hp
    have hball : ∀ᶠ q : ((C.pi n hn).Idx → ℂ) × 𝓔 in 𝓝 (s₀, e₀), q.1 ∈ ball (0 : (C.pi n hn).Idx → ℂ) (Real.exp κ) := (continuous_fst.tendsto (s₀, e₀)).eventually (isOpen_ball.mem_nhds hs₀)
    have hpar (s' : (C.pi n hn).Idx → ℂ) (hs' : s' ∈ ball (0 : (C.pi n hn).Idx → ℂ) (Real.exp κ)) : CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) ((Cubes.shrink 1 Y).piecewise s' 0) := by
      refine ⟨fun i hi _ ↦ Finset.piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
      by_cases hi : i ∈ Cubes.shrink 1 Y
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
        exact (norm_le_pi_norm s' i).trans_lt (mem_ball_zero_iff.1 hs')
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Pi.zero_apply, norm_zero]
        exact Real.exp_pos κ
    have h4 : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsSmallCubeSource E (Y ∩ M) s' (F e₀) 4 (𝔧 e₀) (𝔟 e₀) := by
      intro s' hs'
      rw [hF₀]
      refine ⟨(h𝔟 s' hs').mem, le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ha]) (Real.exp_pos _).le) ?_) (h𝔟 s' hs').le⟩
      exact add_nonneg (WalkLocal.retainedTripleSetLayerNorm_nonneg _ (fun _ ↦ 1) (fun _ ↦ zero_le_one) _) (WalkLocal.landauFieldNorm_nonneg _ (fun _ ↦ 1) (fun _ ↦ zero_le_one) _)
    refine analyticAt_paramCubeSourceField (𝓔 := ((C.pi n hn).Idx → ℂ) × 𝓔) (B := Cubes.shrink 1 Y) (s := fun q ↦ (Cubes.shrink 1 Y).piecewise q.1 0) (F := fun q ↦ F q.2) (𝔧 := fun q ↦ 𝔧 q.2) (𝔟 := fun q ↦ 𝔟 q.2) (e₀ := (s₀, e₀)) hc₁₂
      (hball.mono fun q hq ↦ hpar q.1 hq) (fun i hi ↦ ?_) (hev hdef') h4 (hev hmem) (hev hWc') (fun ν y hy hy' ↦ hpr (hWa' ν y hy hy')) (fun ν ρ y _ _ _ _ ↦ hpr (hKa' ν ρ y)) (fun y _ ↦ hpr (hψa' y)) (fun ν y hy _ ↦ hpr (hpa' ν y hy))
      (fun y hy ↦ hpr (hka' y hy)) (fun ν y hy ↦ hpr (h𝔧a ν y (hsub' hy))) (fun c hc ↦ hpr (h𝔟a c (hsub' hc))) μ x
    simp only [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact AnalyticAt.comp_of_eq (g := fun s' : (C.pi n hn).Idx → ℂ ↦ s' i) (f := fun q : ((C.pi n hn).Idx → ℂ) × 𝓔 ↦ q.1) (x := (s₀, e₀)) (y := s₀) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (C.pi n hn).Idx ↦ ℂ) i).analyticAt s₀) analyticAt_fst rfl

end DomainSeq

end CoreLean.WilsonLoop

end
