module

public import CoreLean.WilsonLoop.Core.GluedPairField
public import CoreLean.WilsonLoop.Core.GluedPairSource

/-!
# The frame of the glued pair of the third field

Core, `lem:boundary-field-third` (`eq:second-pair-frame`), `lem:glued-admissible`(iii), `lem:cut-source-size`: the pair at which the third field of a chain is formed is the configuration which is `c₂` outside `𝒲₂` and the configuration of the fields of the term in it, with the second entry `θJ + (1 - θ)J(c₂)`. In the
gauge `𝗄₂ = k₂ṽ⁻¹` it is the pair of `lem:second-pair-frame`, and in this gauge the field is defined and its source decays.

## Main statements

* `PairFrame.ofEntry`: the frame with a given configuration, second entry and gauge.
* `Label.AreSmallOld.isCubeFieldDefined_ofEntry`: the third field is defined in such a frame if the pair is a regular argument on `Y₂ ∩ W'`.
* `Label.AreSmallOld.IsSecondPairFrame.exists_gluedPairFrame`: **the frame of the glued pair**.

## References

* Core `lem:boundary-field-third`, `lem:glued-admissible`, `lem:second-pair-frame`, `lem:cut-source-size`, `def:chain-fields`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom WalkFamilies

open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The frame `(W, k)` with the second entry `J`** and with the forms `K` and `ψ` (Core, `def:chain-entries`(i)): the third form is the rest `Ad_k⁻¹J - D^*_W K - D_W ψ`. -/
def PairFrame.ofEntry {m : ℕ} [NeZero m] (a : ℂ) (W : Config N m) (k : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ) (J : Form1 N m) (F : SecondEntryForms N m) : PairFrame N m where
  config := W
  K := F.K
  ψ := F.ψ
  p μ x := Ad (k x)⁻¹ (J μ x) - Ds2 a W F.K μ x - D0 a W F.ψ μ x
  gauge := k

omit [NeZero N] in
/-- The second entry of this frame is `J`, at every bond. -/
theorem PairFrame.pairEntry_ofEntry {m : ℕ} [NeZero m] (a : ℂ) (W : Config N m) (k : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ) (J : Form1 N m) (F : SecondEntryForms N m) (μ : Fin 4) (x : Site m) : (PairFrame.ofEntry a W k J F).pairEntry a μ x = J μ x := by
  change Ad (k x) (Ds2 a W F.K μ x + D0 a W F.ψ μ x + (Ad (k x)⁻¹ (J μ x) - Ds2 a W F.K μ x - D0 a W F.ψ μ x)) = J μ x
  have h : Ds2 a W F.K μ x + D0 a W F.ψ μ x + (Ad (k x)⁻¹ (J μ x) - Ds2 a W F.K μ x - D0 a W F.ψ μ x) = Ad (k x)⁻¹ (J μ x) := by abel
  rw [h]
  have h₁ : Ad ((k x)⁻¹)⁻¹ (Ad (k x)⁻¹ (J μ x)) = J μ x := Ad_inv_Ad (k x)⁻¹ (J μ x)
  rwa [inv_inv] at h₁

omit [NeZero N] in
/-- The configuration of this frame is the transform of `W`. -/
theorem PairFrame.pairConfig_ofEntry {m : ℕ} [NeZero m] (a : ℂ) (W : Config N m) (k : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ) (J : Form1 N m) (F : SecondEntryForms N m) : (PairFrame.ofEntry a W k J F).pairConfig = W.gauge k := rfl

/-- **A sequence of domains with a smaller separation** (Core, `eq:separation`): the same domains. -/
def DomainSeq.withSeparation {S : Scales} {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R) (R' : ℕ) (hR : R' ≤ R) : DomainSeq S e he R' where
  Ω := D.Ω
  Ω_zero := D.Ω_zero
  Ω_succ_subset := D.Ω_succ_subset
  Ω_eq_empty := D.Ω_eq_empty
  isUnion := D.isUnion
  sep j h₁ h₂ := (D.sep j h₁ h₂).mono (Nat.add_le_add_right (Nat.mul_le_mul_right (S.L ^ j) (Nat.mul_le_mul_right (S.L ^ e) hR)) 1) subset_rfl subset_rfl

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section Defined

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {κ : ℝ} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The third field is defined in every frame which has a regular argument as its pair on the sites of `Y₂` in `W'`** (Core, `lem:glued-admissible`(iii)): the configuration is that of the argument on the bonds of the domain, and the second entry is its second entry at the interior bonds. Elsewhere both are arbitrary, with values in
`G^c` and `𝔤^c`. -/
theorem isCubeFieldDefined_ofEntry [CompactSpace G.carrier] [ConnectedSpace G.carrier] {K : ArgumentNumbers} (hK : K.Supplies 𝔟.hG C.L) {E : ChainFamilies h𝒳 hL 𝔟 κ} {βd t α γ₀ : ℝ} (hE : K.AdmitsArguments (ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM) E.labelReblock βd t α γ₀)
    (hΩD : E.label.ΩD = ℓ.supportDomain) (hroom : (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L ≤ C.L ^ 𝔟.eMc) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂)
    {s : (C.pi n ℓ.ord_le).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ (ℓ.labelFieldCentre 𝒳 Y₂) (Cubes.shrink 1 Y₂) s)
    {T : Finset (Site C.size)} (hT : T = (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) {q : PairOn N T} {U : SupportField G T} {A' : Form1 N C.size} {F : SecondEntryForms N C.size} (h : (h𝒳.chainOldSeq hL).IsRegularArgument 𝔟.hG n βd t α γ₀ univ q U A' F)
    {W : Config N C.size} (hW : EqOnBondsIn T W q.toConfig) (hWc : ∀ μ x, W μ x ∈ G.complexified) {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : Form1 N C.size} (hJc : ∀ μ x, Ad (k x)⁻¹ (J μ x) ∈ G.lieC) (hJ : ∀ b ∈ innerBondsIn T, Ad (k b.2)⁻¹ (J b.1 b.2) = q.toForm b.1 b.2) :
    (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label (ℓ.labelFieldCentre 𝒳 Y₂) s (PairFrame.ofEntry (C.spacing 0 : ℂ) W k J (F.restrictCells T)) (Cubes.shrink 1 Y₂) := by
  have heM : 𝔟.eMc + 2 ≤ C.eM := 𝔟.eMc_add_two_le
  have hpc : C.L ^ 𝔟.eMc * C.L ^ 2 ≤ C.L ^ C.eM := (pow_add C.L 𝔟.eMc 2).symm.trans_le (Nat.pow_le_pow_right C.L_pos heM)
  have hL2 : 784 ≤ C.L ^ 2 := Nat.pow_le_pow_left hL 2
  have hpc' : C.L ^ 𝔟.eMc * 784 ≤ C.L ^ C.eM := (Nat.mul_le_mul_left (C.L ^ 𝔟.eMc) hL2).trans hpc
  have hrad : C.L ^ 𝔟.eMc ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM
  have hp : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  have hp₀ : 0 < C.L ^ 𝔟.eMc := Nat.pow_pos C.L_pos
  have hp₁ : 28 ≤ C.L ^ 𝔟.eMc := by
    have h₁ : 1 ≤ C.L ^ E.eW := Nat.pow_pos C.L_pos
    have h₂ : 24 * 1 * 28 ≤ (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right 24 (2 * E.label.RW)) h₁) hL
    omega
  have hside : (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)).side = C.L ^ 𝔟.eMc * C.L ^ n := pow_add C.L 𝔟.eMc n
  have hside' : (C.pi n ℓ.ord_le).side = C.L ^ C.eM * C.L ^ n := pow_add C.L C.eM n
  have hside₂ : 4 * (C.L ^ 𝔟.eMc * C.L ^ n) ≤ C.L ^ C.eM * C.L ^ n := by
    have h₁ : 4 * C.L ^ 𝔟.eMc * C.L ^ n ≤ C.L ^ C.eM * C.L ^ n := Nat.mul_le_mul_right (C.L ^ n) (by omega)
    rwa [mul_assoc] at h₁
  have hp₂ : 28 ≤ C.L ^ 𝔟.eMc * C.L ^ n := hp₁.trans (Nat.le_mul_of_pos_right (C.L ^ 𝔟.eMc) hp)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site C.size), S = (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y₂) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset (Site C.size), X = (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)).enlargeSites 1 S := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Finset (Site C.size), W₀ = siteNbhd ℓ.support (C.L ^ 𝔟.eMc) := ⟨_, rfl⟩
  -- the cubes of the side `M_c a_n` about the cubes of the field lie in `Y₂`
  have hXX : (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)).enlargeSites 1 X ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ := fun x hx ↦ by
    have h₁ : x ∈ siteNbhd X (C.L ^ 𝔟.eMc * C.L ^ n - 1 + C.L ^ 𝔟.eMc * C.L ^ n * 1) := by
      rw [← hside]
      exact CubeGrid.enlargeSites_subset_siteNbhd (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)) 1 X hx
    obtain ⟨w, hw, hxw⟩ : ∃ w ∈ X, dinf x w ≤ C.L ^ 𝔟.eMc * C.L ^ n - 1 + C.L ^ 𝔟.eMc * C.L ^ n * 1 := mem_siteNbhd.1 h₁
    have h₂ : w ∈ siteNbhd S (C.L ^ 𝔟.eMc * C.L ^ n - 1 + C.L ^ 𝔟.eMc * C.L ^ n * 1) := by
      rw [← hside]
      exact CubeGrid.enlargeSites_subset_siteNbhd (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)) 1 S (hX ▸ hw)
    obtain ⟨z, hz, hwz⟩ : ∃ z ∈ S, dinf w z ≤ C.L ^ 𝔟.eMc * C.L ^ n - 1 + C.L ^ 𝔟.eMc * C.L ^ n * 1 := mem_siteNbhd.1 h₂
    have h₃ : dinf x z ≤ dinf x w + dinf w z := dinf_triangle x w z
    have h₄ : x ∈ (C.pi n ℓ.ord_le).enlargeSites 1 S := CubeGrid.siteNbhd_subset_enlargeSites (C.pi n ℓ.ord_le) 1 S (mem_siteNbhd.2 ⟨z, hz, by rw [hside']; omega⟩)
    rw [hS, CubeGrid.enlargeSites_unionSites] at h₄
    exact CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 Y₂) h₄
  have hXY : X ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ := (CubeGrid.subset_enlargeSites (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)) 1 X).trans hXX
  have hXT : (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)).enlargeSites 1 X ∩ W₀ ⊆ T := by
    rw [hT, hW₀]
    exact inter_subset_inter hXX (ℓ.siteNbhd_support_subset_linkSupport (ρ := C.L ^ 𝔟.eMc) hrad)
  -- the walks read the pair near the support of the label
  have h27 : 27 ≤ 27 * C.L ^ (C.eM - 𝔟.eMc) := Nat.le_mul_of_pos_right 27 (Nat.pow_pos C.L_pos)
  have hwalk₀ : IsWalkSupport ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).withSeparation 27 h27).toSeqDom n E.eW E.label.RW E.label.ΩD {x | x.cast ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).withSeparation 27 h27).size_eq_N0.symm ∈ W₀} := by
    rw [hΩD, hW₀]
    exact ℓ.isWalkSupport_siteNbhd_support ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).withSeparation 27 h27) subset_rfl ℓ.walkDomain_subset_support hroom
  have hwalk₁ : IsWalkSupport (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom n E.eW E.label.RW E.label.ΩD {x | x.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm ∈ W₀} := ⟨hwalk₀.near_domain, hwalk₀.near_layer⟩
  have hwalk₂ : IsWalkSupport ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).toSeqDom n E.eW E.labelReblock.RW E.labelReblock.ΩD {x | x.cast ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).size_eq_N0.symm ∈ W₀} :=
    ParameterFamilies.isWalkSupport_cast (W₀ := W₀) (ℓ.toDomainSeq.toSeqDom_reblock_reblock 𝔟.eMc_le_eM E.eW_le).symm E.label (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).size_eq_N0.symm hwalk₁
  have hwalk₃ : IsWalkSupport (ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).toSeqDom n E.eW E.labelReblock.RW E.labelReblock.ΩD {x | x.cast (ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).size_eq_N0.symm ∈ W₀} := ⟨hwalk₂.near_domain, hwalk₂.near_layer⟩
  have harg : ((h𝒳.chainOldSeq hL).reblock 𝔟.eMc 𝔟.eMc_le_eM).IsRegularArgument 𝔟.hG n βd t α γ₀ X q U A' F :=
    ⟨h.regular, h.eq, h.form_mem, fun x _ ↦ h.form_le x (mem_univ x), fun x _ ↦ h.grad_le x (mem_univ x), h.J_mem, h.forms, h.size⟩
  -- the sites within the distance `2` of those which the walks read
  have hnear : ∀ u ∈ S ∩ W₀, ∀ w : Site C.size, dinf w u ≤ 2 → w ∈ X ∧ w ∈ T := fun u hu w hw ↦ by
    obtain ⟨hu₁, hu₂⟩ : u ∈ S ∧ u ∈ W₀ := mem_inter.1 hu
    have h₁ : w ∈ X := by
      rw [hX]
      exact CubeGrid.siteNbhd_subset_enlargeSites (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)) 1 S (mem_siteNbhd.2 ⟨u, hu₁, by rw [hside]; omega⟩)
    rw [hW₀] at hu₂
    obtain ⟨v, hv, huv⟩ : ∃ v ∈ ℓ.support, dinf u v ≤ C.L ^ 𝔟.eMc := mem_siteNbhd.1 hu₂
    have h₂ : dinf w v ≤ dinf w u + dinf u v := dinf_triangle w u v
    have h₃ : w ∈ ℓ.linkSupport := ℓ.siteNbhd_support_subset_linkSupport (ρ := C.L ^ 𝔟.eMc + 2) (by omega) (mem_siteNbhd.2 ⟨v, hv, by omega⟩)
    exact ⟨h₁, hT ▸ mem_inter.2 ⟨hXY h₁, h₃⟩⟩
  have hKm : ∀ μ ν x, (F.restrictCells T).K μ ν x ∈ G.lieC := h.forms.restrictCells_K_mem 𝔟.hG
  have hψm : ∀ x, (F.restrictCells T).ψ x ∈ G.lieC := h.forms.restrictCells_ψ_mem 𝔟.hG
  have hpm : ∀ μ x, (PairFrame.ofEntry (C.spacing 0 : ℂ) W k J (F.restrictCells T)).p μ x ∈ G.lieC := fun μ x ↦
    (G.lieCSubmodule 𝔟.hG).sub_mem ((G.lieCSubmodule 𝔟.hG).sub_mem (hJc μ x) (Ds2_mem (C.spacing 0 : ℂ) 𝔟.hG hWc hKm μ x)) (WilsonLoop.D0_mem 𝔟.hG hWc hψm μ x)
  have hdef : ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).IsCubeFieldDefined E.labelReblock (ℓ.labelFieldCentre 𝒳 Y₂) s (PairFrame.ofEntry (C.spacing 0 : ℂ) W k J (F.restrictCells T)) (Cubes.shrink 1 Y₂) := by
    refine hK.isCubeFieldDefined_of_eqOn (D := (h𝒳.chainOldSeq hL).reblock 𝔟.eMc 𝔟.eMc_le_eM) (D' := ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM) (hn := ℓ.ord_le) (X := X) (W := T) (W₀ := W₀) 𝔟.eMc_le_eM (chainOldΩ_of_gt n.lt_succ_self) (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) hE hs
      (labelFieldCentre_subset_shrink hY) (hX ▸ CubeGrid.isUnion_enlargeSites (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)) 1 S) (by rw [hX, ← hS]; exact CubeGrid.subset_enlargeSites (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)) 1 S) hwalk₃ hXT harg hKm hψm hpm
      h.forms.restrictCells_K_antisymm ⟨fun _ _ ↦ rfl, fun μ x hx _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ rfl⟩
    -- the configuration and the third form at a bond which the walks read
    obtain ⟨u, hu⟩ : ∃ u : Site C.size, u = x.cast ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).size_eq_N0.symm := ⟨_, rfl⟩
    have hu₁ : u ∈ S ∩ W₀ := by rw [hu, hS]; exact hx
    have hT₂ : ∀ w : Site C.size, dinf w u ≤ 2 → w ∈ T := fun w hw ↦ (hnear u hu₁ w hw).2
    have hd₀ : dinf u u ≤ 2 := by rw [dinf_self]; exact Nat.zero_le 2
    have hd (ν : Fin 4) : dinf (u + unit C.size ν) u ≤ 1 := dinf_add_unit u ν
    have hd' (ν : Fin 4) : dinf (u - unit C.size ν) u ≤ 1 := dinf_sub_unit u ν
    have hub (ν : Fin 4) : (ν, u) ∈ bondsIn T := mem_bondsIn.2 ⟨hT₂ u hd₀, hT₂ (u + unit C.size ν) ((hd ν).trans one_le_two)⟩
    have hub' (ν : Fin 4) : (ν, u - unit C.size ν) ∈ bondsIn T := mem_bondsIn.2 ⟨hT₂ (u - unit C.size ν) ((hd' ν).trans one_le_two), by rw [sub_add_cancel]; exact hT₂ u hd₀⟩
    have hin : ∀ Q : Finset (Site C.size), (∀ w : Site C.size, dinf w u ≤ 2 → w ∈ Q) → (μ, u) ∈ innerBondsIn Q := fun Q hQ ↦
      innerBondsIn_mono (fun w hw ↦ by
        obtain ⟨v, hv, hwv⟩ : ∃ v ∈ ({u} : Finset (Site C.size)), dinf w v ≤ 1 := mem_siteNbhd.1 hw
        rw [mem_singleton.1 hv] at hwv
        exact hQ w (hwv.trans one_le_two)) (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self u) μ)
    have hinT : (μ, u) ∈ innerBondsIn T := hin T hT₂
    have hinX : (μ, u) ∈ innerBondsIn X := hin X fun w hw ↦ (hnear u hu₁ w hw).1
    have e₁ : Ds2 (C.spacing 0 : ℂ) W (F.restrictCells T).K μ u = Ds2 (C.spacing 0 : ℂ) q.toConfig (F.restrictCells T).K μ u := Ds2_congr (X := T) (U := W) (U' := q.toConfig) (C.spacing 0 : ℂ) hW (F.restrictCells T).K (b := (μ, u)) hinT
    have e₂ : D0 (C.spacing 0 : ℂ) W (F.restrictCells T).ψ μ u = D0 (C.spacing 0 : ℂ) q.toConfig (F.restrictCells T).ψ μ u := D0_congr (X := T) (U := W) (U' := q.toConfig) (C.spacing 0 : ℂ) hW (F.restrictCells T).ψ (b := (μ, u)) (hub μ)
    have e₃ : Ad (k u)⁻¹ (J μ u) = q.toForm μ u := hJ (μ, u) hinT
    have e₄ : (q.frame (C.spacing 0 : ℂ) F X).p μ u = q.toForm μ u - Ds2 (C.spacing 0 : ℂ) q.toConfig (F.restrictCells T).K μ u - D0 (C.spacing 0 : ℂ) q.toConfig (F.restrictCells T).ψ μ u := dite_eq_left hinX
    constructor
    · change W.cast ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).size_eq_N0 μ x = q.toConfig.cast ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).size_eq_N0 μ x
      rw [Config.cast_apply_eq, Config.cast_apply_eq, ← hu]
      exact hW (μ, u) (hub μ)
    · change Form1.cast ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).size_eq_N0 (fun μ x ↦ Ad (k x)⁻¹ (J μ x) - Ds2 (C.spacing 0 : ℂ) W (F.restrictCells T).K μ x - D0 (C.spacing 0 : ℂ) W (F.restrictCells T).ψ μ x) μ x =
        Form1.cast ((ℓ.toDomainSeq.reblock 𝔟.eMc 𝔟.eMc_le_eM).reblock E.eW E.eW_le).size_eq_N0 (q.frame (C.spacing 0 : ℂ) F X).p μ x
      rw [Form1.cast_apply_eq, Form1.cast_apply_eq, ← hu, e₄, e₁, e₂, e₃]
  exact (DomainSeq.isCubeFieldDefined_cast_iff (DomainSeq.reblock_separation_eq C.toScales 27 𝔟.eMc_le_eM E.eW_le).symm rfl (ℓ.toDomainSeq.toSeqDom_reblock_reblock 𝔟.eMc_le_eM E.eW_le).symm).1 hdef

end Defined

section Glued

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) (Y₂ : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The gauge `𝗄₂ = k₂ṽ⁻¹`** (Core, `eq:second-pair-frame`) on the domain `(Y₂ ∖ 𝒲₂) ∩ W'` of the second link, and `1` elsewhere. -/
def gluedGauge (v k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (x : Site C.size) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  if x ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y then k₂ x * (ℓ.secondFrameGauge P 𝒳 Y₂ v x)⁻¹ else 1

variable {h𝒳 hL 𝔟 Y₂} {v k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {c₂ U₂ W : Config N C.size} {A y S₀ : Form1 N C.size} {θ' : Site C.size → ℝ} {U : Config N C.size}

omit [NeZero N] in
/-- **In the gauge `𝗄₂` the configuration of the glued pair is `e^{ia₀𝔞''}V`** (Core, `lem:boundary-field-third`, `lem:cut-source-size`(d)) on the bonds of `Y₂` with both ends in `W' ∪ 𝒲₂`: the second configuration is the transform of `W₂` by `k₂`, which is `ṽ` next to `𝒲₂`, and on the bonds with an end in `𝒲₂` both sides are `U₂`. -/
theorem eqOnBondsIn_gluedConfig (hc₂ : EqOnBondsIn (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y c₂ (W.gauge k₂)) (hk : ∀ x ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1 → k₂ x = ℓ.secondFrameGauge P 𝒳 Y₂ v x)
    (hW : EqOnBondsIn (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y (W.gauge (ℓ.secondFrameGauge P 𝒳 Y₂ v)) (expMul (C.spacing 0 : ℂ) (ℓ.secondFrameForm P 𝒳 Y₂ θ' v y S₀ A) (ℓ.secondFrameField P 𝒳 Y₂ θ' v A U))) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P.toOperationParams 𝒳 2)) ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂).gauge (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂)⁻¹)
      (expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y S₀ A) (ℓ.surfaceField P 𝒳 Y₂ θ' v A U U₂)) := by
  rintro ⟨μ, x⟩ hb
  obtain ⟨hx, hx'⟩ : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∧ x + unit C.size μ ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P.toOperationParams 𝒳 2) := mem_bondsIn.1 hb
  obtain ⟨T, hT⟩ : ∃ T : Finset (Site C.size), T = (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y := ⟨_, rfl⟩
  have hTeq : T = ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport := hT
  have hmem : ∀ z ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P.toOperationParams 𝒳 2), z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 → z ∈ T := fun z hz hzW ↦ by
    obtain ⟨h₁, h₂⟩ : z ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∧ z ∈ ℓ.linkSupport ∪ ℓ.chainNbhd P.toOperationParams 𝒳 2 := mem_inter.1 hz
    rw [hTeq]
    exact mem_inter.2 ⟨mem_sdiff.2 ⟨h₁, hzW⟩, (mem_union.1 h₂).resolve_right hzW⟩
  have hnot : ∀ z ∈ T, z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun z hz ↦ by
    rw [hTeq] at hz
    exact (mem_sdiff.1 (mem_inter.1 hz).1).2
  have hg : ∀ z : Site C.size, h𝒳.gluedGauge hL 𝔟 Y₂ v k₂ z = if z ∈ T then k₂ z * (ℓ.secondFrameGauge P 𝒳 Y₂ v z)⁻¹ else 1 := fun z ↦ by rw [hT]; rfl
  rw [← hT] at hc₂ hk hW
  change ((h𝒳.gluedGauge hL 𝔟 Y₂ v k₂)⁻¹ x) * ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂ μ x * ((h𝒳.gluedGauge hL 𝔟 Y₂ v k₂)⁻¹ (x + unit C.size μ))⁻¹ = expU ((Complex.I * (C.spacing 0 : ℂ)) • ℓ.surfaceForm P 𝒳 Y₂ θ' v y S₀ A μ x) * ℓ.surfaceField P 𝒳 Y₂ θ' v A U U₂ μ x
  rw [Pi.inv_apply, Pi.inv_apply, inv_inv, hg x, hg (x + unit C.size μ)]
  by_cases hO : (μ, x) ∈ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳)
  · -- a bond outside `𝒲₂`
    obtain ⟨h₁, h₂⟩ : x ∈ ℓ.chainOuterRegion P.toOperationParams 𝒳 ∧ x + unit C.size μ ∈ ℓ.chainOuterRegion P.toOperationParams 𝒳 := mem_bondsIn.1 hO
    have hxT : x ∈ T := hmem x hx (mem_compl.1 h₁)
    have hxT' : x + unit C.size μ ∈ T := hmem (x + unit C.size μ) hx' (mem_compl.1 h₂)
    have hbT : (μ, x) ∈ bondsIn T := mem_bondsIn.2 ⟨hxT, hxT'⟩
    have e₁ : ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂ μ x = c₂ μ x := ite_eq_left hO
    have e₂ : ℓ.surfaceField P 𝒳 Y₂ θ' v A U U₂ μ x = ℓ.secondFrameField P 𝒳 Y₂ θ' v A U μ x := ite_eq_left hO
    have e₃ : ℓ.surfaceForm P 𝒳 Y₂ θ' v y S₀ A μ x = ℓ.secondFrameForm P 𝒳 Y₂ θ' v y S₀ A μ x := Form1.ofBondsIn_of_mem (X := ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport) (fun b ↦ ℓ.secondFrameForm P 𝒳 Y₂ θ' v y S₀ A b.1.1 b.1.2) (b := (μ, x)) (hTeq ▸ hbT)
    have e₄ : c₂ μ x = k₂ x * W μ x * (k₂ (x + unit C.size μ))⁻¹ := hc₂ (μ, x) hbT
    have e₅ : ℓ.secondFrameGauge P 𝒳 Y₂ v x * W μ x * (ℓ.secondFrameGauge P 𝒳 Y₂ v (x + unit C.size μ))⁻¹ = expU ((Complex.I * (C.spacing 0 : ℂ)) • ℓ.secondFrameForm P 𝒳 Y₂ θ' v y S₀ A μ x) * ℓ.secondFrameField P 𝒳 Y₂ θ' v A U μ x := hW (μ, x) hbT
    rw [ite_eq_left hxT, ite_eq_left hxT', e₁, e₂, e₃, e₄, ← e₅]
    group
  · -- a bond with an end in `𝒲₂`
    have hone : ∀ z z' : Site C.size, z' ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 → dinf z z' ≤ 1 → (if z ∈ T then k₂ z * (ℓ.secondFrameGauge P 𝒳 Y₂ v z)⁻¹ else 1) = 1 := fun z z' hz' hzz' ↦ by
      by_cases hz : z ∈ T
      · rw [ite_eq_left hz, hk z hz (mem_siteNbhd.2 ⟨z', hz', hzz'⟩), mul_inv_cancel]
      · exact ite_eq_right hz
    have hd₁ : dinf (x + unit C.size μ) x ≤ 1 := dinf_add_unit x μ
    have hd₂ : dinf x (x + unit C.size μ) ≤ 1 := (dinf_comm x (x + unit C.size μ)).trans_le hd₁
    have hd₀ : ∀ z : Site C.size, dinf z z ≤ 1 := fun z ↦ by rw [dinf_self]; exact Nat.zero_le 1
    have hend : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 ∨ x + unit C.size μ ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 := by
      by_contra h
      exact hO (mem_bondsIn.2 ⟨mem_compl.2 fun h₁ ↦ h (Or.inl h₁), mem_compl.2 fun h₁ ↦ h (Or.inr h₁)⟩)
    have hgx : (if x ∈ T then k₂ x * (ℓ.secondFrameGauge P 𝒳 Y₂ v x)⁻¹ else 1) = 1 := hend.elim (fun h ↦ hone x x h (hd₀ x)) fun h ↦ hone x (x + unit C.size μ) h hd₂
    have hgx' : (if x + unit C.size μ ∈ T then k₂ (x + unit C.size μ) * (ℓ.secondFrameGauge P 𝒳 Y₂ v (x + unit C.size μ))⁻¹ else 1) = 1 := hend.elim (fun h ↦ hone (x + unit C.size μ) x h hd₁) fun h ↦ hone (x + unit C.size μ) (x + unit C.size μ) h (hd₀ (x + unit C.size μ))
    have hbT : (μ, x) ∉ bondsIn (((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport) := fun h ↦ by
      rw [← hTeq] at h
      exact hend.elim (hnot x (mem_bondsIn.1 h).1) (hnot (x + unit C.size μ) (mem_bondsIn.1 h).2)
    have e₁ : ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂ μ x = U₂ μ x := ite_eq_right hO
    have e₂ : ℓ.surfaceField P 𝒳 Y₂ θ' v A U U₂ μ x = U₂ μ x := ite_eq_right hO
    have e₃ : ℓ.surfaceForm P 𝒳 Y₂ θ' v y S₀ A μ x = 0 := Form1.ofBondsIn_of_notMem (fun b ↦ ℓ.secondFrameForm P 𝒳 Y₂ θ' v y S₀ A b.1.1 b.1.2) hbT
    have e₄ : expU ((Complex.I * (C.spacing 0 : ℂ)) • (0 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by rw [smul_zero, expU_zero]
    rw [hgx, hgx', e₁, e₂, e₃, e₄, one_mul, inv_one, mul_one, one_mul]

omit [NeZero N] in
/-- **In the gauge `𝗄₂` the second entry of the glued pair is `θJ(e^{ia₀𝔞''}V) + (1 - θ)Ad_ṽ J(W₂)`** (Core, `lem:second-pair-frame`(iii), `lem:cut-source-size`(c)) at the interior bonds of `Y₂ ∩ W'`: where `θ ≠ 1` the plaquettes of the bond lie outside `𝒲₂`. -/
theorem Ad_gluedGauge_inv_cutPairEntry {hG : G.LieInput} {eMc : ℕ} {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P.toOperationParams 𝒳 eMc θ θ₁) (hv : ∀ x, v x ∈ G.lieCStabilizer) (hkc : ∀ x ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, k₂ x ∈ G.lieCStabilizer)
    (hc₂ : EqOnBondsIn (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y c₂ (W.gauge k₂)) {V : Config N C.size}
    (hV : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂).gauge (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂)⁻¹) V) {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport)) :
    Ad (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂ b.2)⁻¹ (ℓ.cutPairEntry P.toOperationParams 𝒳 hG θ c₂ U₂ (current (C.spacing 0 : ℂ) hG c₂) b.1 b.2) =
      (θ b.2 : ℂ) • current (C.spacing 0 : ℂ) hG V b.1 b.2 + (1 - θ b.2 : ℂ) • AdF1 (ℓ.secondFrameGauge P 𝒳 Y₂ v) (current (C.spacing 0 : ℂ) hG W) b.1 b.2 := by
  classical
  obtain ⟨μ, x⟩ := b
  obtain ⟨T, hT⟩ : ∃ T : Finset (Site C.size), T = (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y := ⟨_, rfl⟩
  have hTeq : T = ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport := hT
  have hvm : ∀ z : Site C.size, ℓ.secondFrameGauge P 𝒳 Y₂ v z ∈ G.lieCStabilizer := fun z ↦ by
    unfold secondFrameGauge
    split_ifs
    exacts [hv z, one_mem G.lieCStabilizer]
  have hg : ∀ z : Site C.size, h𝒳.gluedGauge hL 𝔟 Y₂ v k₂ z = if z ∈ T then k₂ z * (ℓ.secondFrameGauge P 𝒳 Y₂ v z)⁻¹ else 1 := fun z ↦ by rw [hT]; rfl
  rw [← hT] at hkc hc₂
  have hgm : ∀ z : Site C.size, (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂)⁻¹ z ∈ G.lieCStabilizer := fun z ↦ by
    rw [Pi.inv_apply, hg z]
    split_ifs with hz
    exacts [inv_mem (mul_mem (hkc z hz) (inv_mem (hvm z))), inv_mem (one_mem G.lieCStabilizer)]
  -- the part with the current of the glued configuration
  have e₁ : Ad (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂ x)⁻¹ (current (C.spacing 0 : ℂ) hG (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂) μ x) = current (C.spacing 0 : ℂ) hG V μ x := by
    have h₁ : current (C.spacing 0 : ℂ) hG ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂).gauge (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂)⁻¹) μ x = Ad ((h𝒳.gluedGauge hL 𝔟 Y₂ v k₂)⁻¹ x) (current (C.spacing 0 : ℂ) hG (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂) μ x) :=
      current_gauge_apply_of_mem_lieCStabilizer (C.spacing 0 : ℂ) hG (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂) (u := (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂)⁻¹) (x := x) (fun z _ ↦ hgm z) μ
    exact h₁.symm.trans (current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) hG hV (b := (μ, x)) hb)
  -- the part with the current of the second configuration
  have e₂ : (1 - θ x : ℂ) • Ad (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂ x)⁻¹ (current (C.spacing 0 : ℂ) hG c₂ μ x) = (1 - θ x : ℂ) • Ad (ℓ.secondFrameGauge P 𝒳 Y₂ v x) (current (C.spacing 0 : ℂ) hG W μ x) := by
    by_cases hx : θ x = 1
    · rw [hx, Complex.ofReal_one, sub_self, zero_smul, zero_smul]
    have hfar : ∀ z ∈ siteNbhd {x} 1, z ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun z hz hzW ↦ hx (hθ.eq_one x (by
      obtain ⟨w, hw, hzw⟩ : ∃ w ∈ ({x} : Finset (Site C.size)), dinf z w ≤ 1 := mem_siteNbhd.1 hz
      rw [mem_singleton.1 hw] at hzw
      have h₁ : 0 < C.L ^ eMc * C.L ^ P.oldOrder n := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
      exact mem_siteNbhd.2 ⟨z, hzW, (dinf_comm x z).trans_le (by omega)⟩))
    have hbT : (μ, x) ∈ innerBondsIn T := by
      refine mem_innerBondsIn.2 fun ν hν ↦ ?_
      obtain ⟨h₁, h₂⟩ : plaqCorners x ν μ ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport ∧ plaqCorners (x - unit C.size ν) ν μ ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport := mem_innerBondsIn.1 hb ν hν
      obtain ⟨h₃, h₄⟩ : plaqCorners x ν μ ⊆ siteNbhd {x} 1 ∧ plaqCorners (x - unit C.size ν) ν μ ⊆ siteNbhd {x} 1 := mem_innerBondsIn.1 (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ) ν hν
      have h₅ : ∀ z : Site C.size, z ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport → z ∈ siteNbhd {x} 1 → z ∈ T := fun z hz hz' ↦ by
        rw [hTeq]
        exact mem_inter.2 ⟨mem_sdiff.2 ⟨(mem_inter.1 hz).1, hfar z hz'⟩, (mem_inter.1 hz).2⟩
      exact ⟨fun z hz ↦ h₅ z (h₁ hz) (h₃ hz), fun z hz ↦ h₅ z (h₂ hz) (h₄ hz)⟩
    have hxT : x ∈ T := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn T hbT)).1
    obtain ⟨k', hk'⟩ : ∃ k' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, k' = fun z ↦ if z ∈ T then k₂ z else 1 := ⟨_, rfl⟩
    have hk'm : ∀ z : Site C.size, k' z ∈ G.lieCStabilizer := fun z ↦ by
      rw [hk']
      dsimp only
      split_ifs with hz
      exacts [hkc z hz, one_mem G.lieCStabilizer]
    have hk'T : ∀ z ∈ T, k₂ z = k' z := fun z hz ↦ by rw [hk']; exact (ite_eq_left hz).symm
    have h₆ : EqOnBondsIn T c₂ (W.gauge k') := fun b' hb' ↦ (hc₂ b' hb').trans (EqOnBondsIn.gauge (V := T) (U := W) (U' := W) (u := k₂) (v := k') (fun _ _ ↦ rfl) hk'T b' hb')
    have h₇ : current (C.spacing 0 : ℂ) hG c₂ μ x = Ad (k₂ x) (current (C.spacing 0 : ℂ) hG W μ x) := by
      rw [hk'T x hxT]
      exact (current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) hG h₆ (b := (μ, x)) hbT).trans (current_gauge_apply_of_mem_lieCStabilizer (C.spacing 0 : ℂ) hG W (u := k') (x := x) (fun z _ ↦ hk'm z) μ)
    have h₈ : (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂ x)⁻¹ * k₂ x = ℓ.secondFrameGauge P 𝒳 Y₂ v x := by rw [hg x, ite_eq_left hxT]; group
    rw [h₇, ← Ad_mul, h₈]
  change Ad (h𝒳.gluedGauge hL 𝔟 Y₂ v k₂ x)⁻¹ ((θ x : ℂ) • current (C.spacing 0 : ℂ) hG (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂) μ x + (1 - θ x : ℂ) • current (C.spacing 0 : ℂ) hG c₂ μ x) = (θ x : ℂ) • current (C.spacing 0 : ℂ) hG V μ x + (1 - θ x : ℂ) • Ad (ℓ.secondFrameGauge P 𝒳 Y₂ v x) (current (C.spacing 0 : ℂ) hG W μ x)
  rw [Ad_add, Ad_smul, Ad_smul, e₁, e₂]

end Glued

section Exists

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} [CompactSpace G.carrier]

/-- **The frame of the glued pair** (Core, `lem:boundary-field-third`, `eq:second-pair-frame`, `lem:glued-admissible`): let the second configuration `c₂` be the transform by `k₂` of `W₂ = e^{ia₀𝔶₂}W₀` on the domain of the second link, let the conclusions of `lem:second-pair-frame` hold, and let the configuration of the inner problem be
regular. Then the glued pair has a frame with the gauge `𝗄₂` and with values in `G^c`, which has the configuration and the second entry of the pair on every bond, and which is `e^{ia₀𝔞''}V` on `Y₂ ∩ (W' ∪ 𝒲₂)`; and the third field is defined in it for all families which admit its numbers. -/
theorem IsSecondPairFrame.exists_gluedPairFrame [ConnectedSpace G.carrier] {U : GField G C.size} {v k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A y : Form1 N C.size} {θ' : Site C.size → ℝ} {B : FlowBase N C.toScales} {β K t τ₀ ς s₂ sh α t' n' r γ₀ b tΛ : ℝ} {F : Data G C.toScales}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} {c₂ : Config N C.size} (H : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y B β K t τ₀ ς s₂ sh) (hin : h𝒳.IsInnerRegular 𝔫.toBoundaryParams hL F α) (hv : ℓ.IsSecondBoxes P 𝒳 Y₂ b tΛ U.toConfig h₀ v A)
    (hM₁ : 5 ≤ 𝔫.toBoundaryParams.M₁) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) {θ θ₁ : Site C.size → ℝ} (hθ : ℓ.IsChainCut P.toOperationParams 𝒳 𝔫.toBoundaryParams.eMc θ θ₁) (hθ₀ : ∀ x, θ x ∈ Set.Icc 0 1) (hθd : ∀ x z, |θ x - θ z| ≤ (d1 x z : ℝ) / (C.L : ℝ) ^ P.oldOrder n)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hr : r = 2 * (K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)))) (hr₀ : 0 ≤ r) (hr' : r ≤ 1 / (48 * √N)) (hα₀ : 0 ≤ α) (ht : 0 ≤ K * (t + ς)) (ht' : K * (t + ς) ≤ t') (hα : α ≤ t') (hn₀ : 0 ≤ n') (hn' : K * (τ₀ + ς + s₂) ≤ n') (hγ : 0 ≤ K * (γ₀ + s₂))
    {F₀ : SecondEntryForms N C.size} (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) U.toConfig (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG B.config b.1.1 b.1.2) (hs₀ : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) U.toConfig (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y β γ₀)
    (hc₂m : ∀ μ x, c₂ μ x ∈ G.complexified) (hkm : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, k₂ x ∈ G.complexified) (hkb : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (k₂ x)⁻¹ Z‖ ≤ 16 * ‖Z‖)
    (hkv : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1 → k₂ x = ℓ.secondFrameGauge P 𝒳 Y₂ v x) (hc₂ : EqOnBondsIn (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y c₂ ((expMul (C.spacing 0 : ℂ) y B.config).gauge k₂)) :
    ∃ F₂ : PairFrame N C.size, F₂.gauge = (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) ∧ F₂.pairConfig = (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig) ∧ (∀ μ x, F₂.pairEntry (C.spacing 0 : ℂ) μ x = (ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) μ x) ∧ (∀ μ x, F₂.config μ x ∈ G.complexified) ∧ F₂.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂) ∧
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P.toOperationParams 𝒳 2)) F₂.config (expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig)) ∧
      (∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport), F₂.pairEntry (C.spacing 0 : ℂ) b.1 b.2 = Ad (F₂.gauge b.2) ((θ b.2 : ℂ) • current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig)) b.1 b.2 +
        (1 - θ b.2 : ℂ) • AdF1 (ℓ.secondFrameGauge P 𝒳 Y₂ v) (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) y B.config)) b.1 b.2)) ∧
      ∀ {Kn : ArgumentNumbers}, Kn.Supplies 𝔫.toBoundaryParams.hG C.L → ∀ {κ : ℝ} {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, Kn.AdmitsArguments (ℓ.toDomainSeq.reblock 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.eMc_le_eM) E.labelReblock β t' n' (9 * (1029 * N * r + (C.L : ℝ) ^ 3 * α + K * (γ₀ + s₂))) →
        E.label.ΩD = ℓ.supportDomain → (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L ≤ C.L ^ 𝔫.toBoundaryParams.eMc → ∀ s : (C.pi n ℓ.ord_le).Idx → ℂ, CubeSystem.IsCubeParameters κ (ℓ.labelFieldCentre 𝒳 Y₂) (Cubes.shrink 1 Y₂) s →
          (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label (ℓ.labelFieldCentre 𝒳 Y₂) s F₂ (Cubes.shrink 1 Y₂) := by
  have hGc : G.carrier ≤ G.complexified := G.carrier_le_complexified
  have hst : G.complexified ≤ G.lieCStabilizer := G.complexified_le_lieCStabilizer 𝔫.cubeTest.hG
  have hvG : ∀ x : Site C.size, ℓ.secondFrameGauge P 𝒳 Y₂ v x ∈ G.carrier := secondFrameGauge_mem hv.gauge_mem
  have hgv : ∀ x : Site C.size, (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) x = if x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y then k₂ x * (ℓ.secondFrameGauge P 𝒳 Y₂ v x)⁻¹ else 1 := fun _ ↦ rfl
  have hgm : ∀ x : Site C.size, (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) x ∈ G.complexified := fun x ↦ by
    rw [hgv x]
    split_ifs with hx
    exacts [G.complexified.mul_mem (hkm x hx) (G.complexified.inv_mem (hGc (hvG x))), G.complexified.one_mem]
  have hCm : ∀ μ x, (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig) μ x ∈ G.complexified := fun μ x ↦ by
    unfold cutPairConfig
    split_ifs
    exacts [hc₂m μ x, hGc ((h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).isGField_toConfig μ x)]
  have hWm : ∀ μ x, ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig).gauge (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂)⁻¹) μ x ∈ G.complexified := fun μ x ↦
    G.complexified.mul_mem (G.complexified.mul_mem (G.complexified.inv_mem (hgm x)) (hCm μ x)) (G.complexified.inv_mem (G.complexified.inv_mem (hgm (x + unit C.size μ))))
  have hback : ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig).gauge (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂)⁻¹).gauge (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) = (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig) := by
    funext μ x
    simp only [Config.gauge, Pi.inv_apply, inv_inv]
    group
  have hconf : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P.toOperationParams 𝒳 2)) ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig).gauge (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂)⁻¹) (expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig)) := eqOnBondsIn_gluedConfig hc₂ hkv H.gauge_eq
  have hsub : ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P.toOperationParams 𝒳 2) := inter_subset_inter_left subset_union_left
  have hconf' : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig).gauge (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂)⁻¹) (expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig)) := fun b hb ↦ hconf b (bondsIn_mono hsub hb)
  have hentry : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport), Ad ((h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) b.2)⁻¹ ((ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) b.1 b.2) = (θ b.2 : ℂ) • current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig)) b.1 b.2 +
      (1 - θ b.2 : ℂ) • AdF1 (ℓ.secondFrameGauge P 𝒳 Y₂ v) (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) y B.config)) b.1 b.2 := fun b hb ↦
    Ad_gluedGauge_inv_cutPairEntry hθ (fun x ↦ hst (hGc (hv.gauge_mem x))) (fun x hx ↦ hst (hkm x hx)) hc₂ hconf' hb
  have hJm : ∀ μ x, Ad ((h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) x)⁻¹ ((ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) μ x) ∈ G.lieC := fun μ x ↦
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem (hst (hgm x))) ((G.lieCSubmodule 𝔫.cubeTest.hG).add_mem ((G.lieCSubmodule 𝔫.cubeTest.hG).smul_mem (θ x : ℂ) (current_mem_lieC (C.spacing 0 : ℂ) 𝔫.cubeTest.hG hCm μ x))
      ((G.lieCSubmodule 𝔫.cubeTest.hG).smul_mem (1 - θ x : ℂ) (current_mem_lieC (C.spacing 0 : ℂ) 𝔫.cubeTest.hG hc₂m μ x)))
  obtain ⟨V, hV⟩ : ∃ V : GField G C.size, V.toConfig = (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig) := ⟨GField.ofConfig (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig) (isGField_surfaceField hv (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).isGField_toConfig), rfl⟩
  obtain ⟨q, hqU, hqJ⟩ : ∃ q : PairOn N ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport), (∀ b : bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport), q.U b = ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig).gauge (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂)⁻¹) b.1.1 b.1.2) ∧ ∀ b : bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport), q.J b = Ad ((h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) b.1.2)⁻¹ ((ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) b.1.1 b.1.2) := ⟨⟨fun b ↦ ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig).gauge (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂)⁻¹) b.1.1 b.1.2, fun b ↦ Ad ((h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) b.1.2)⁻¹ ((ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) b.1.1 b.1.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨Ff, hFf⟩ : ∃ Ff : SecondEntryForms N C.size, Ff = (SecondEntryForms.ofSurfaceMove 𝔫.toBoundaryParams.hG V.toConfig (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A)).glue (ℓ.secondFrameEntry P 𝒳 𝔫.cubeTest.hG (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y Y₂ θ' v A U.toConfig B.config y F₀) (C.spacing 0 : ℂ) V.toConfig θ := ⟨_, rfl⟩
  have harg : (h𝒳.chainOldSeq hL).IsRegularArgument 𝔫.cubeTest.hG n β t' n' (9 * (1029 * N * r + (C.L : ℝ) ^ 3 * α + K * (γ₀ + s₂))) univ q (SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) V) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) Ff := by
    rw [hFf]
    exact H.isRegularArgument (T := ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport)) (V := V) (r := r) (γ₀ := γ₀) (n' := n') (t' := t') (F₀ := F₀) (q := q) hin hM₁ hY subset_rfl hV hθ hθ₀ hθd hβ₀ hβ₁ hr hr₀ hr' hα₀ ht ht' hα hn₀ hn' hγ hF₀ hs₀ (fun b ↦ (hqU b).trans ((hconf' b.1 b.2).trans (by rw [hV]))) (fun b ↦ by rw [hqJ b]; exact hJm b.1.1 b.1.2)
      fun b hb ↦ (hqJ ⟨b, innerBondsIn_subset_bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) hb⟩).trans ((hentry b hb).trans (by rw [hV]))
  refine ⟨PairFrame.ofEntry (C.spacing 0 : ℂ) ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig).gauge (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂)⁻¹) (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) (ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) (Ff.restrictCells ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport)), rfl, hback, PairFrame.pairEntry_ofEntry (C.spacing 0 : ℂ) ((ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig).gauge (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂)⁻¹) (h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) (ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) (Ff.restrictCells ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport)), hWm, ⟨fun x _ ↦ hst (hgm x), fun x _ Z ↦ ?_⟩, hconf, fun b hb ↦ ?_, ?_⟩
  · -- the inverse of the gauge is bounded
    change ‖Ad ((h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) x)⁻¹ Z‖ ≤ 16 * ‖Z‖
    have hZ : ‖Z‖ ≤ 16 * ‖Z‖ := le_mul_of_one_le_left (norm_nonneg Z) (by norm_num)
    rw [hgv x]
    split_ifs with hx
    · rw [_root_.mul_inv_rev, inv_inv, Ad_mul, SmallPlaquettes.norm_Ad_unitary G (hvG x)]
      exact hkb x hx Z
    · rwa [inv_one, Ad_one]
  · rw [PairFrame.pairEntry_ofEntry, ← hentry b hb]
    have h₁ : Ad (((h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) b.2)⁻¹)⁻¹ (Ad ((h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) b.2)⁻¹ ((ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) b.1 b.2)) = (ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) b.1 b.2 := Ad_inv_Ad ((h𝒳.gluedGauge hL 𝔫.toBoundaryParams Y₂ v k₂) b.2)⁻¹ ((ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂)) b.1 b.2)
    rw [inv_inv] at h₁
    exact h₁.symm
  · intro Kn hKn κ E hE hΩD hroom s hs
    exact isCubeFieldDefined_ofEntry (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams) (T := ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport)) (q := q) (F := Ff) hKn hE hΩD hroom hY hs rfl harg (fun b hb ↦ (hqU ⟨b, hb⟩).symm.trans (PairOn.toConfig_of_mem q hb).symm) hWm hJm
      fun b hb ↦ (hqJ ⟨b, innerBondsIn_subset_bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) hb⟩).symm.trans (PairOn.toForm_of_mem q (innerBondsIn_subset_bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) hb)).symm

end Exists

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
