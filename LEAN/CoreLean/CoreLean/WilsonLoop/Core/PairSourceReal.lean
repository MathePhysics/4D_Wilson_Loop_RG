module

public import CoreLean.WilsonLoop.Core.GluedPairFrame
public import CoreLean.WilsonLoop.Core.PairSourceOnSupport
public import CoreLean.WilsonLoop.Core.ParameterFieldReal

/-!
# The field with a source is real for a pair which is real on the support of the walks

Core, `prop:parameter-field`(vi), `def:chain-entries`: the field reads the pair and the source in the cubes of the walks only. It is therefore real if they are real there.

* `DomainSeq.paramCubeSourceField_piProj`: the field reads the projection of the source onto `𝔤ᶜ` only.
* `DomainSeq.paramCubeSourceField_mem_lie_of_walkCubes`: **the field is real** for a pair, a source, and data which are real in the cubes of the walks.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom PairConcrete SequenceIndex Transports WalkBridge WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace DomainSeq

variable {C : CubeSystem} {e₁ R n : ℕ} {he : e₁ ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e₁ he R} {hn : n ≤ C.k} {κ : ℝ} {hG : G.LieInput} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}

/-- **The field reads the projection of the source onto `𝔤ᶜ` only** (Core, `eq:fixed-point-maps`, `def:chain-fields`): the operator `G̃(s)` of the fixed-point map is given on the forms with values in `𝔤ᶜ`. -/
theorem paramCubeSourceField_piProj {A₀ : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hk : ∀ x, F.gauge x ∈ G.lieCStabilizer) :
    (∀ a : ℝ, D.IsSmallCubeSource E A₀ s F a (fun μ x ↦ piProj hG (𝔧 μ x)) 𝔟 ↔ D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟) ∧ D.paramCubeSourceField E A₀ s F (fun μ x ↦ piProj hG (𝔧 μ x)) 𝔟 = D.paramCubeSourceField E A₀ s F 𝔧 𝔟 := by
  have h₁ : E.force (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) (D.torusParameters s) (F.toQuad D) (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 fun μ x ↦ piProj hG (𝔧 μ x))) =
      E.force (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) (D.torusParameters s) (F.toQuad D) (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧)) := by
    refine congrArg (E.operators (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) (D.torusParameters s) (F.toQuad D)).green (Subtype.ext (funext fun μ ↦ Set.indicator_congr fun x _ ↦ ?_))
    change piProj hG (Ad (F.gauge (x.cast D.size_eq_N0.symm))⁻¹ (Form1.cast D.size_eq_N0 (fun μ x ↦ piProj hG (𝔧 μ x)) μ x)) = piProj hG (Ad (F.gauge (x.cast D.size_eq_N0.symm))⁻¹ (Form1.cast D.size_eq_N0 𝔧 μ x))
    rw [Form1.cast_apply_eq, Form1.cast_apply_eq, proj_Ad_of_mem_lieCStabilizer hG (G.lieCStabilizer.inv_mem (hk _)), proj_Ad_of_mem_lieCStabilizer hG (G.lieCStabilizer.inv_mem (hk _)), SequenceOperators.piProj_idem]
  refine ⟨fun a ↦ ⟨fun h ↦ ⟨h.mem, ?_⟩, fun h ↦ ⟨h.mem, ?_⟩⟩, ?_⟩
  · have h₂ := h.le
    rwa [h₁] at h₂
  · rw [h₁]
    exact h.le
  · rw [paramCubeSourceField, paramCubeSourceField, ParameterFamilies.framedSourceSolution, ParameterFamilies.framedSourceSolution, ParameterFamilies.sourceSolution, ParameterFamilies.sourceSolution, h₁]

/-- **The field with a source is real if the pair and the source are real in the cubes of the walks** (Core, `prop:parameter-field`(iv), (vi), (vii)): let `T` be a set of sites which contains the enlarged cubes of the walks with the neighbours of their sites. At real parameters the field has values in `𝔤`, if in the cubes of the field the transformation is real, the configuration is real on the bonds with both ends in `T`, the second entry and the projection of the source onto `𝔤ᶜ` are real at the sites whose neighbours lie in `T`, and the data are hermitian. -/
theorem paramCubeSourceField_mem_lie_of_walkCubes [CompactSpace G.carrier] [ConnectedSpace G.carrier] {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {T : Finset (Site C.size)}
    (hT : ∀ q : WalkFamilies.Cube D.toSeqDom E.hM E.hR, (toDomainsDirichlet D.toSeqDom E.hM E.hR E.hD).InD q → ∀ r ≤ E.RW, enl q (r + 9) ⊆ {x | siteNbhd {x.cast D.size_eq_N0.symm} 1 ⊆ T})
    (hE : E.IsReal) (hEJ : E.IsPairFunction) (h : D.IsCubeFieldDefined E A₀ s F B) (hWc : ∀ μ x, F.config μ x ∈ G.complexified) (hkc : ∀ x, F.gauge x ∈ G.lieCStabilizer) (hs : ∀ i ∉ A₀, (s i).im = 0) (h𝔟 : D.IsSmallCubeSource E A₀ s F 1 𝔧 𝔟)
    (hk : ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), F.gauge x ∈ G.carrier)
    (hW : ∀ b ∈ bondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) ∩ T), F.config b.1 b.2 ∈ G.carrier)
    (hJ : ∀ b ∈ innerBondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)), siteNbhd {b.2} 1 ⊆ T → (F.pairEntry (C.spacing 0 : ℂ) b.1 b.2).conjTranspose = F.pairEntry (C.spacing 0 : ℂ) b.1 b.2)
    (h𝔧 : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), siteNbhd {x} 1 ⊆ T → piProj hG (𝔧 μ x) ∈ G.lie)
    (h𝔟R : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → (𝔟 c).conjTranspose = 𝔟 c) (μ : Fin 4) (x : Site C.size) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x ∈ G.lie := by
  classical
  -- the projection of the source
  obtain ⟨h𝔭₁, h𝔭₂⟩ := paramCubeSourceField_piProj (D := D) (E := E) (A₀ := A₀) (s := s) (F := F) (𝔧 := 𝔧) (𝔟 := 𝔟) hkc
  obtain ⟨𝔧₁, h𝔧₁⟩ : ∃ 𝔧₁ : Form1 N C.size, 𝔧₁ = fun μ x ↦ piProj hG (𝔧 μ x) := ⟨_, rfl⟩
  have h𝔧R : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), siteNbhd {x} 1 ⊆ T → 𝔧₁ μ x ∈ G.lie := by
    rw [h𝔧₁]
    exact h𝔧
  rw [← h𝔧₁] at h𝔭₁ h𝔭₂
  have h𝔟₁ : D.IsSmallCubeSource E A₀ s F 1 𝔧₁ 𝔟 := (h𝔭₁ 1).2 h𝔟
  rw [← h𝔭₂]
  -- the pair which is trivial off `T`
  obtain ⟨W', hW'⟩ : ∃ W' : Config N C.size, ∀ ν y, W' ν y = if (ν, y) ∈ bondsIn T then F.config ν y else 1 := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J' : Form1 N C.size, ∀ ν y, J' ν y = if siteNbhd {y} 1 ⊆ T then F.pairEntry (C.spacing 0 : ℂ) ν y else 0 := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨𝔧', h𝔧'⟩ : ∃ 𝔧' : Form1 N C.size, ∀ ν y, 𝔧' ν y = if siteNbhd {y} 1 ⊆ T then 𝔧₁ ν y else 0 := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : PairFrame N C.size, F' = PairFrame.ofEntry (C.spacing 0 : ℂ) W' F.gauge J' ⟨F.K, F.ψ, F.p⟩ := ⟨_, rfl⟩
  have hJc : ∀ ν y, F.pairEntry (C.spacing 0 : ℂ) ν y ∈ G.lieC := fun ν y ↦
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (hkc y) ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (Ds2_mem (C.spacing 0 : ℂ) hG hWc h.K_mem ν y) (D0_mem hG hWc h.ψ_mem ν y)) (h.p_mem ν y))
  -- next to a site whose neighbours lie in `T` the remainders agree
  have hpp (ν : Fin 4) (y : Site C.size) (hy : siteNbhd {y} 1 ⊆ T) : F'.p ν y = F.p ν y := by
    have hWe : EqOnBondsIn (siteNbhd {y} 1) W' F.config := fun b hb ↦ by
      obtain ⟨h₁, h₂⟩ : b.2 ∈ siteNbhd {y} 1 ∧ b.2 + unit _ b.1 ∈ siteNbhd {y} 1 := mem_bondsIn.1 hb
      rw [hW', ite_eq_left (show (b.1, b.2) ∈ bondsIn T from mem_bondsIn.2 ⟨hy h₁, hy h₂⟩)]
    have hin : (ν, y) ∈ innerBondsIn (siteNbhd {y} 1) := mk_mem_innerBondsIn_siteNbhd (mem_singleton_self y) ν
    have h₂ : Ds2 (C.spacing 0 : ℂ) W' F.K ν y = Ds2 (C.spacing 0 : ℂ) F.config F.K ν y := Ds2_congr (X := siteNbhd {y} 1) (U := W') (U' := F.config) (C.spacing 0 : ℂ) hWe F.K (b := (ν, y)) hin
    have h₃ : D0 (C.spacing 0 : ℂ) W' F.ψ ν y = D0 (C.spacing 0 : ℂ) F.config F.ψ ν y := D0_congr (X := siteNbhd {y} 1) (U := W') (U' := F.config) (C.spacing 0 : ℂ) hWe F.ψ (b := (ν, y)) (innerBondsIn_subset_bondsIn _ hin)
    have h₄ : J' ν y = Ad (F.gauge y) (Ds2 (C.spacing 0 : ℂ) F.config F.K ν y + D0 (C.spacing 0 : ℂ) F.config F.ψ ν y + F.p ν y) := by
      rw [hJ', ite_eq_left hy]
      rfl
    rw [hF']
    change Ad (F.gauge y)⁻¹ (J' ν y) - Ds2 (C.spacing 0 : ℂ) W' F.K ν y - D0 (C.spacing 0 : ℂ) W' F.ψ ν y = F.p ν y
    rw [h₄, h₂, h₃, Ad_inv_Ad]
    abel
  obtain ⟨Wp, hWp⟩ : ∃ Wp : Set (Site (SequenceAverages.N0 D.toSeqDom)), Wp = {x | siteNbhd {x.cast D.size_eq_N0.symm} 1 ⊆ T} := ⟨_, rfl⟩
  rw [← hWp] at hT
  have hΦ : (F'.toQuad D).EqOn (F.toQuad D) Wp := by
    refine ⟨fun y _ ↦ ?_, fun ν y hy hy' ↦ ⟨?_, ?_⟩, fun ν ρ y _ _ _ _ ↦ ?_⟩
    · rw [hF']
      rfl
    · rw [hWp] at hy hy'
      have h₁ : y.cast D.size_eq_N0.symm ∈ T := hy (subset_siteNbhd _ _ (mem_singleton_self _))
      have h₂ : y.cast D.size_eq_N0.symm + unit _ ν ∈ T := by
        rw [← Site.cast_add_unit]
        exact hy' (subset_siteNbhd _ _ (mem_singleton_self _))
      have h₃ : F'.config = W' := by rw [hF']; rfl
      change F'.config.cast D.size_eq_N0 ν y = F.config.cast D.size_eq_N0 ν y
      rw [Config.cast_apply_eq, Config.cast_apply_eq, h₃, hW', ite_eq_left (show (ν, y.cast D.size_eq_N0.symm) ∈ bondsIn T from mem_bondsIn.2 ⟨h₁, h₂⟩)]
    · rw [hWp] at hy
      change Form1.cast D.size_eq_N0 F'.p ν y = Form1.cast D.size_eq_N0 F.p ν y
      rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
      exact hpp ν (y.cast D.size_eq_N0.symm) hy
    · rw [hF']
      rfl
  have hg' : F'.gauge = F.gauge := by rw [hF']; rfl
  have hW'c : ∀ ν y, W' ν y ∈ G.complexified := fun ν y ↦ by
    rw [hW']
    split_ifs
    · exact hWc ν y
    · exact G.complexified.one_mem
  have hJ'c : ∀ ν y, J' ν y ∈ G.lieC := fun ν y ↦ by
    rw [hJ']
    split_ifs
    · exact hJc ν y
    · exact (G.lieCSubmodule hG).zero_mem
  have h' : D.IsCubeFieldDefined E A₀ s F' B := by
    have hadm : WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) {x | x.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)} (F'.toQuad D) :=
      WalkFamilies.admissible_QXT_eqOn_cubes (Φ' := F'.toQuad D) (W' := Wp) G E.ccube E.cE E.RX E.γ E.β h.adm hΦ fun q r hq hr _ ↦ hT q hq r hr
    rw [hF'] at hadm ⊢
    refine { parameters := h.parameters, K_mem := h.K_mem, ψ_mem := h.ψ_mem, p_mem := fun ν y ↦ ?_, skew := h.skew, adm := hadm }
    exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (G.lieCStabilizer.inv_mem (hkc y)) (hJ'c ν y)) (Ds2_mem (C.spacing 0 : ℂ) hG hW'c h.K_mem ν y)) (D0_mem hG hW'c h.ψ_mem ν y)
  have h𝔧𝔧₁ (ν : Fin 4) (y : Site (SequenceAverages.N0 D.toSeqDom)) (hy : y ∈ Wp) : 𝔧' ν (y.cast D.size_eq_N0.symm) = 𝔧₁ ν (y.cast D.size_eq_N0.symm) := by
    rw [hWp] at hy
    rw [h𝔧', ite_eq_left (show siteNbhd {y.cast D.size_eq_N0.symm} 1 ⊆ T from hy)]
  obtain ⟨h₁, h₂⟩ : (∀ a : ℝ, 0 ≤ a → D.IsSmallCubeSource E A₀ s F a 𝔧₁ 𝔟 → D.IsSmallCubeSource E A₀ s F' a 𝔧' 𝔟) ∧ (D.IsSmallCubeSource E A₀ s F 1 𝔧₁ 𝔟 → D.paramCubeSourceField E A₀ s F' 𝔧' 𝔟 = D.paramCubeSourceField E A₀ s F 𝔧₁ 𝔟) :=
    paramCubeSourceField_eq_of_walkCubes (E := E) (F := F') (F' := F) (𝔧 := 𝔧') (𝔧' := 𝔧₁) (𝔟 := 𝔟) (Wp := Wp) hT h' h hΦ hg' h𝔧𝔧₁
  rw [← h₂ h𝔟₁]
  refine paramCubeSourceField_mem_lie hE hEJ h' ⟨fun ν y hy hy' ↦ ?_, fun b hb ↦ ?_, fun y hy ↦ ?_⟩ hs (h₁ 1 zero_le_one h𝔟₁) h𝔟R (fun ν y hy ↦ ?_) μ x
  · have h₃ : F'.config = W' := by rw [hF']; rfl
    rw [h₃, hW']
    split_ifs with hyT
    · obtain ⟨h₄, h₅⟩ : y ∈ T ∧ y + unit _ ν ∈ T := mem_bondsIn.1 hyT
      exact hW (ν, y) (mem_bondsIn.2 ⟨mem_inter.2 ⟨hy, h₄⟩, mem_inter.2 ⟨hy', h₅⟩⟩)
    · exact G.carrier.one_mem
  · rw [hF', PairFrame.pairEntry_ofEntry, hJ']
    split_ifs with hyT
    · exact hJ b hb hyT
    · exact Matrix.conjTranspose_zero
  · rw [hg']
    exact hk y hy
  · rw [h𝔧']
    split_ifs with hyT
    · exact h𝔧R ν y hy hyT
    · exact G.zero_mem_lie

end DomainSeq

end CoreLean.WilsonLoop

end
