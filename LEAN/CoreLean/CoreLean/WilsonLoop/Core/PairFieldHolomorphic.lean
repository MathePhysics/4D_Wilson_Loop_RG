module

public import CoreLean.WilsonLoop.Core.CubeFieldComponents
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.ParameterFieldHolomorphic
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The fields of the chain along a holomorphic family of pairs

Core, `def:chain-entries`, `prop:parameter-field`(iv), (vi): the fields of the chain are functions of the pair, and the forms `K`, `ψ`, `p` of a frame are chosen for every pair. Along a holomorphic family of pairs these forms need not be holomorphic. Near a point of the family the field is that of the frame with the forms `K`, `ψ` of the point and with the remainder `p`, which is then holomorphic.

* `CubeGrid.mk_mem_innerBondsIn_of_shrink`: the bonds at a site of `Y⁻` are interior bonds of `Y`.
* `DomainSeq.analyticAt_paramCubeField_of_pair`: **the field is holomorphic along a holomorphic family of pairs**.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex

/-- The bonds at a site of `Y⁻` are interior bonds of `Y`. -/
theorem CubeGrid.mk_mem_innerBondsIn_of_shrink {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {Y : Finset (C.pi n hn).Idx} {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites (Cubes.shrink 1 Y)) (μ : Fin 4) :
    (μ, x) ∈ innerBondsIn ((C.pi n hn).unionSites Y) := by
  refine innerBondsIn_mono ?_ (mk_mem_innerBondsIn_siteNbhd hx μ)
  refine ((siteNbhd_mono (Finset.Subset.refl _) ?_).trans ((C.pi n hn).siteNbhd_subset_enlargeSites 1 ((C.pi n hn).unionSites (Cubes.shrink 1 Y)))).trans (CubeGrid.enlargeSites_unionSites_subset_iff.2 (Finset.Subset.refl (Cubes.shrink 1 Y)))
  rw [mul_one]
  exact (C.pi n hn).side_pos

namespace DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
  {C : CubeSystem} {e₁ R n : ℕ} {he : e₁ ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e₁ he R} {hn : n ≤ C.k} {κ : ℝ} {hG : G.LieInput} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}

/-- **The field on the cubes along a holomorphic family of pairs** (Core, `def:chain-entries`, `prop:parameter-field`(iii), (iv), (vi)): let the frames `F e` of pairs, with configurations in `G^c`, be those of the proposition for all parameters on the cubes of `Y⁻`, for the smaller local domains, with data which are small with the factors `1` and `16`. If the configuration and the transformation of the frame, the second entry of the pair, the parameters, and the data
are holomorphic at `e₀`, then the field is. Nothing is assumed on the forms of the frames. -/
theorem analyticAt_paramCubeField_of_pair [CompactSpace G.carrier] [ConnectedSpace G.carrier] {Y M : Finset (C.pi n hn).Idx} {s : 𝓔 → (C.pi n hn).Idx → ℂ} {F : 𝓔 → PairFrame N C.size} {𝔟 : 𝓔 → LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {e₀ : 𝓔}
    (hκ : 0 < κ) (hE : E.IsPairFunction) (hM : Y ∩ M ⊆ Cubes.shrink 1 Y)
    (hs : ∀ᶠ e in 𝓝 e₀, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) (s e))
    (hsa : ∀ i ∈ Cubes.shrink 1 Y, AnalyticAt ℂ (fun e ↦ s e i) e₀)
    (hdef : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsCubeFieldDefined E.shrink (Y ∩ M) s' (F e) (Cubes.shrink 1 Y))
    (h𝔟 : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsSmallCubeData E (Y ∩ M) s' (F e) 1 (𝔟 e) ∧ D.IsSmallCubeData E (Y ∩ M) s' (F e) 16 (𝔟 e))
    (hWc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, (F e).config μ x ∈ G.complexified)
    (hWa : ∀ b ∈ bondsIn ((C.pi n hn).unionSites Y), AnalyticAt ℂ (fun e ↦ ((F e).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hka : ∀ x ∈ (C.pi n hn).unionSites Y, AnalyticAt ℂ (fun e ↦ ((F e).gauge x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hJa : ∀ b ∈ innerBondsIn ((C.pi n hn).unionSites Y), AnalyticAt ℂ (fun e ↦ (F e).pairEntry (C.spacing 0 : ℂ) b.1 b.2) e₀)
    (h𝔟a : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites Y → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) (μ : Fin 4) (x : Site C.size) :
    AnalyticAt ℂ (fun e ↦ D.paramCubeField E (Y ∩ M) (s e) (F e) (𝔟 e) μ x) e₀ := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Finset (Site C.size), X = (C.pi n hn).unionSites Y := ⟨_, rfl⟩
  have hAB : (Y ∩ M) ∪ Cubes.shrink 1 Y ⊆ Cubes.shrink 1 Y := union_subset hM (Finset.Subset.refl _)
  have hsub {y : Site C.size} (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) : y ∈ (C.pi n hn).unionSites (Cubes.shrink 1 Y) := CubeGrid.unionSites_mono hAB hy
  have hsub' {y : Site C.size} (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) : y ∈ X := hX ▸ CubeGrid.unionSites_mono (Cubes.shrink_subset 1 Y) (hsub hy)
  have hin {y : Site C.size} (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) (ν : Fin 4) : (ν, y) ∈ innerBondsIn X := hX ▸ CubeGrid.mk_mem_innerBondsIn_of_shrink (hsub hy) ν
  rw [← hX] at hWa hka hJa h𝔟a
  -- the second entry in the frame, and the remainder for the forms at the point
  obtain ⟨j, hj⟩ : ∃ j : 𝓔 → Form1 N C.size, j = fun e ↦ SecondEntryForms.secondEntry ⟨(F e).K, (F e).ψ, (F e).p⟩ (C.spacing 0 : ℂ) (F e).config := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : 𝓔 → Form1 N C.size, d = fun e ν y ↦ Ds2 (C.spacing 0 : ℂ) (F e).config (F e₀).K ν y + D0 (C.spacing 0 : ℂ) (F e).config (F e₀).ψ ν y := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : 𝓔 → Form1 N C.size, p' = fun e ν y ↦ if (ν, y) ∈ innerBondsIn X then j e ν y - d e ν y else (F e₀).p ν y := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : 𝓔 → PairFrame N C.size, F' = fun e ↦ ⟨(F e).config, (F e₀).K, (F e₀).ψ, p' e, (F e).gauge⟩ := ⟨_, rfl⟩
  have hjd (e : 𝓔) (ν : Fin 4) (y : Site C.size) : j e ν y = Ds2 (C.spacing 0 : ℂ) (F e).config (F e).K ν y + D0 (C.spacing 0 : ℂ) (F e).config (F e).ψ ν y + (F e).p ν y := by rw [hj]; rfl
  have hp₀ : p' e₀ = (F e₀).p := by
    funext ν y
    rw [hp']
    by_cases h : (ν, y) ∈ innerBondsIn X
    · beta_reduce
      rw [ite_eq_left h, hjd, hd]
      beta_reduce
      abel
    · exact ite_eq_right h
  have hF₀ : F' e₀ = F e₀ := by
    rw [hF']
    beta_reduce
    rw [hp₀]
  -- parameters which live on the cubes of `Y⁻`
  have h0 : CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) (0 : (C.pi n hn).Idx → ℂ) := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]; exact Real.exp_pos κ⟩
  have hlie : ∀ᶠ e in 𝓝 e₀, (∀ ν ρ y, (F' e).K ν ρ y ∈ G.lieC ∧ (F' e).K ν ρ y = -(F' e).K ρ ν y) ∧ (∀ y, (F' e).ψ y ∈ G.lieC) ∧ ∀ ν y, (F' e).p ν y ∈ G.lieC := by
    have h₀ := hdef.self_of_nhds 0 h0
    filter_upwards [hdef, hWc] with e he hW
    have h₁ := he 0 h0
    rw [hF']
    refine ⟨fun ν ρ y ↦ ⟨h₀.K_mem ν ρ y, h₀.skew ν ρ y⟩, h₀.ψ_mem, fun ν y ↦ ?_⟩
    change p' e ν y ∈ G.lieC
    rw [hp']
    beta_reduce
    split_ifs with h
    · rw [hjd, hd]
      exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (Ds2_mem (C.spacing 0 : ℂ) hG hW h₁.K_mem ν y) (D0_mem hG hW h₁.ψ_mem ν y)) (h₁.p_mem ν y))
        ((G.lieCSubmodule hG).add_mem (Ds2_mem (C.spacing 0 : ℂ) hG hW h₀.K_mem ν y) (D0_mem hG hW h₀.ψ_mem ν y))
    · exact h₀.p_mem ν y
  -- the remainder is holomorphic
  have hpa (ν : Fin 4) (y : Site C.size) (hb : (ν, y) ∈ innerBondsIn X) : AnalyticAt ℂ (fun e ↦ p' e ν y) e₀ := by
    have hyX : y ∈ X := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
    have hja : AnalyticAt ℂ (fun e ↦ j e ν y) e₀ := by
      refine (analyticAt_Ad_inv (k := fun e ↦ (F e).gauge y) (X := fun e ↦ (F e).pairEntry (C.spacing 0 : ℂ) ν y) (hka y hyX) (hJa (ν, y) hb)).congr (.of_forall fun e ↦ ?_)
      change Ad ((F e).gauge y)⁻¹ (Ad ((F e).gauge y) (SecondEntryForms.secondEntry ⟨(F e).K, (F e).ψ, (F e).p⟩ (C.spacing 0 : ℂ) (F e).config ν y)) = j e ν y
      rw [Ad_inv_Ad, hj]
    -- the configuration on the bonds of `X`, continued by `1`
    obtain ⟨V, hV⟩ : ∃ V : 𝓔 → Config N C.size, V = fun e ρ z ↦ if (ρ, z) ∈ bondsIn X then (F e).config ρ z else 1 := ⟨_, rfl⟩
    have hVX (e : 𝓔) : EqOnBondsIn X (F e).config (V e) := fun b hb' ↦ by rw [hV]; exact (ite_eq_left hb').symm
    have hVa (ρ : Fin 4) (z : Site C.size) : AnalyticAt ℂ (fun e ↦ (V e ρ z : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
      rw [hV]
      by_cases h : (ρ, z) ∈ bondsIn X
      · simp only [h, ↓reduceIte]
        exact hWa (ρ, z) h
      · simp only [h, ↓reduceIte]
        exact analyticAt_const
    have hda : AnalyticAt ℂ (fun e ↦ d e ν y) e₀ := by
      have h₁ : AnalyticAt ℂ (fun e ↦ Ds2 (C.spacing 0 : ℂ) (V e) (F e₀).K ν y) e₀ := analyticAt_Ds2 (U := V) (K := fun _ ↦ (F e₀).K) hVa (fun _ _ _ ↦ analyticAt_const) ν y
      have h₂ : AnalyticAt ℂ (fun e ↦ D0 (C.spacing 0 : ℂ) (V e) (F e₀).ψ ν y) e₀ := analyticAt_D0 (U := V) (ψ := fun _ ↦ (F e₀).ψ) (hVa ν y) fun _ ↦ analyticAt_const
      refine (h₁.add h₂).congr (.of_forall fun e ↦ ?_)
      rw [hd]
      exact congrArg₂ (· + ·) (Ds2_congr (C.spacing 0 : ℂ) (hVX e) (F e₀).K hb).symm (D0_congr (C.spacing 0 : ℂ) (hVX e) (F e₀).ψ (innerBondsIn_subset_bondsIn X hb)).symm
    refine (hja.sub hda).congr (.of_forall fun e ↦ ?_)
    rw [hp']
    exact (ite_eq_left hb).symm
  -- the field of the frame with the forms at the point
  have hWc' : ∀ᶠ e in 𝓝 e₀, ∀ ν y, y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y) → (F' e).config ν y ∈ G.complexified := by
    rw [hF']
    exact hWc.mono fun e he ν y _ ↦ he ν y
  have hWa' (ν : Fin 4) (y : Site C.size) (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) (hy' : y + unit _ ν ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) :
      AnalyticAt ℂ (fun e ↦ ((F' e).config ν y : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
    rw [hF']
    exact hWa (ν, y) (mem_bondsIn.2 ⟨hsub' hy, hsub' hy'⟩)
  have hKa' (ν ρ : Fin 4) (y : Site C.size) : AnalyticAt ℂ (fun e ↦ (F' e).K ν ρ y) e₀ := by
    rw [hF']
    exact analyticAt_const
  have hψa' (y : Site C.size) : AnalyticAt ℂ (fun e ↦ (F' e).ψ y) e₀ := by
    rw [hF']
    exact analyticAt_const
  have hpa' (ν : Fin 4) (y : Site C.size) (hy : y ∈ (C.pi n hn).unionSites ((Y ∩ M) ∪ Cubes.shrink 1 Y)) : AnalyticAt ℂ (fun e ↦ (F' e).p ν y) e₀ := by
    rw [hF']
    exact hpa ν y (hin hy ν)
  have hdef' : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsCubeFieldDefined E (Y ∩ M) s' (F' e) (Cubes.shrink 1 Y) :=
    eventually_isCubeFieldDefined (F := F') (by rw [hF₀]; exact hdef.self_of_nhds) hlie hWc' hWa' (fun ν ρ y _ _ _ _ ↦ hKa' ν ρ y) (fun y _ ↦ hψa' y) fun ν y hy _ ↦ hpa' ν y hy
  have hsm : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ (Y ∩ M) (Cubes.shrink 1 Y) s' → D.IsSmallCubeData E (Y ∩ M) s' (F' e) 1 (𝔟 e) := by
    rw [hF']
    exact h𝔟.mono fun e he s' hs' ↦ (he s' hs').1
  have H := analyticAt_paramCubeField_of_eventually (F := F') (𝔟 := 𝔟) hs hsa hdef' (fun s' hs' ↦ hsm.mono fun e he ↦ he s' hs') hWc' hWa' (fun ν ρ y _ _ _ _ ↦ hKa' ν ρ y) (fun y _ ↦ hψa' y) (fun ν y hy _ ↦ hpa' ν y hy)
    (fun y hy ↦ by rw [hF']; exact hka y (hsub' hy)) (fun c hc ↦ h𝔟a c (hsub' hc)) μ x
  refine H.congr ?_
  filter_upwards [hs, hdef, hdef', h𝔟, hsm, hWc] with e hse h₁ h₂ h₃ h₄ h₅
  have hcub : CubeSystem.fieldCubes (Y ∩ M) (s e) ⊆ Cubes.shrink 1 Y := hse.fieldCubes_subset.trans hAB
  have hpair : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites Y) (F e) (F' e) := by
    refine ⟨fun b _ ↦ by rw [hF']; rfl, fun b hb ↦ ?_, fun y _ ↦ by rw [hF']; change ((F e).gauge y)⁻¹ * (F e).gauge y ∈ G.carrier; rw [inv_mul_cancel]; exact G.carrier.one_mem⟩
    rw [← hX] at hb
    have h₆ : SecondEntryForms.secondEntry ⟨(F' e).K, (F' e).ψ, (F' e).p⟩ (C.spacing 0 : ℂ) (F' e).config b.1 b.2 = j e b.1 b.2 := by
      have h₇ : p' e b.1 b.2 = j e b.1 b.2 - d e b.1 b.2 := by rw [hp']; exact ite_eq_left hb
      have h₈ : SecondEntryForms.secondEntry ⟨(F' e).K, (F' e).ψ, (F' e).p⟩ (C.spacing 0 : ℂ) (F' e).config b.1 b.2 = d e b.1 b.2 + p' e b.1 b.2 := by rw [hF', hd]; rfl
      rw [h₈, h₇]
      abel
    have h₉ : (F' e).pairEntry (C.spacing 0 : ℂ) b.1 b.2 = Ad ((F e).gauge b.2) (j e b.1 b.2) := by
      rw [← h₆, hF']
      rfl
    rw [h₉, hj]
    rfl
  by_cases hx : x ∈ (C.pi n hn).unionSites Y
  · exact (paramCubeField_apply_eq_on_subdomain hκ hE (Finset.Subset.refl Y) (h₁ (s e) hse).of_shrink (h₂ (s e) hse) hcub (fun _ _ _ ↦ rfl) hpair (fun b _ ↦ by rw [hF']; exact h₅ b.1 b.2) (fun _ _ ↦ rfl) (h₃ (s e) hse).2 (h₄ (s e) hse) hx μ).symm
  · have hx' : x ∉ (C.pi n hn).unionSites (CubeSystem.fieldCubes (Y ∩ M) (s e)) := fun h ↦ hx (CubeGrid.unionSites_mono (hcub.trans (Cubes.shrink_subset 1 Y)) h)
    rw [paramCubeField_apply_eq_zero hx', paramCubeField_apply_eq_zero hx']

end DomainSeq

end CoreLean.WilsonLoop

end
