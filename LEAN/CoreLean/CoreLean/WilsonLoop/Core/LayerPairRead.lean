module

public import CoreLean.WilsonLoop.Core.ExplicitMove
public import CoreLean.WilsonLoop.Core.LayerPairExplicit
public import CoreLean.WilsonLoop.Core.JoinedGood
public import CoreLean.WilsonLoop.Core.StepArgPairSpace

@[expose] public section

/-!
# The arguments of a step and the space of pairs of several scales

Core, `def:pair-space-layers` and the proof of `prop:chain-membership`(ii). The domain of a new boundary term lies in the space of pairs of several scales of the new label. The
condition is put on the representatives of the arguments, so that it holds on open sets.

* `IsLayerPairRep.congr_pair`, `PairOn.layerPairSpace_congr`: the space reads the first entry at the bonds of the set and the second at its interior bonds.
* `layerRead`: the representatives whose pair on `Z` lies in the space; `restrict_mem_layerPairSpace`: the arguments of a step with such representatives lie in the space.
* `isGoodAt_layerRead`: near the representatives of a joined pair all representatives have this property.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} {G : GaugeGroup N}

section Congr

variable {C : CubeSystem} {βd Br β : ℝ} {Ωs : ℕ → Finset (Site C.size)} {j : ℕ} {Z : Finset (Site C.size)} {α₀ α₁ : ℕ → ℝ} {bd : LayerBounds} {q q' : PairOn N Z}

/-- The conditions of `def:pair-space-layers` read the first entry of the pair, and the second at the interior bonds. -/
theorem IsLayerPairRep.congr_pair {U : SupportField G Z} {A' : Form1 N C.size} {F : SecondEntryForms N C.size} (h : IsLayerPairRep C G βd Br Ωs j bd q U A' F)
    (hU : ∀ b, q.U b = q'.U b) (hJ : ∀ b, b.1 ∈ innerBondsIn Z → q.J b = q'.J b) (hJ' : ∀ b, q'.J b ∈ G.lieC) : IsLayerPairRep C G βd Br Ωs j bd q' U A' F where
  eq b := (hU b).symm.trans (h.eq b)
  forms := ⟨h.forms.K_mem, h.forms.K_antisymm, h.forms.ψ_mem, h.forms.p_mem, fun b hb => (hJ ⟨b, innerBondsIn_subset_bondsIn Z hb⟩ hb).symm.trans (h.forms.eq b hb)⟩
  J_mem := hJ'
  plaq_le := h.plaq_le
  plaq_pair_le m hm x μ ν hμ hp hx := by
    have e : q'.toConfig = q.toConfig := congrArg (fun V => PairOn.toConfig ⟨V, q.J⟩) (funext fun b => (hU b).symm)
    rw [e]
    exact h.plaq_pair_le m hm x μ ν hμ hp hx
  size := h.size
  box_class := h.box_class
  box_top := h.box_top
  form_mem := h.form_mem
  form_le := h.form_le
  grad_le := h.grad_le

/-- **The space of several scales reads the first entry of the pair, and the second at the interior bonds.** -/
theorem PairOn.layerPairSpace_congr [NeZero N] {P : PairSpaceParams N C G} (h : q ∈ layerPairSpace P Ωs j Z α₀ α₁) (hU : ∀ b, q.U b = q'.U b)
    (hJ : ∀ b, b.1 ∈ innerBondsIn Z → q.J b = q'.J b) (hJ' : ∀ b, q'.J b ∈ G.lieC) : q' ∈ layerPairSpace P Ωs j Z α₀ α₁ :=
  let ⟨U, A', F, k⟩ := h
  ⟨U, A', F, k.congr_pair hU hJ hJ'⟩

end Congr

variable [NeZero N] {hG : G.LieInput} {C' : CubeSystem} {he : C'.eM ≤ C'.mT} {R : ℕ} [NeZero R] (D : DomainSeq C'.toScales C'.eM he R) (P : PairSpaceParams N C' G) {i j : ℕ}
  {Z Y : Finset (Site C'.size)} {Ωs : ℕ → Finset (Site C'.size)} {α₀ α₁ : ℕ → ℝ}

/-- The pair of a representative on the bonds of `Z`. -/
def RepArgs.pairOnSites (Z : Finset (Site C'.size)) (x : RepArgs N (SequenceAverages.N0 D.toSeqDom) i) : PairOn N Z :=
  ⟨fun b => x.config (aC D.toSeqDom) b.1.1 (b.1.2.cast D.size_eq_N0), fun b => x.current (aC D.toSeqDom) b.1.1 (b.1.2.cast D.size_eq_N0)⟩

/-- **The representatives whose pair on `Z` lies in the space of several scales.** -/
def layerRead (Ωs : ℕ → Finset (Site C'.size)) (j : ℕ) (Z : Finset (Site C'.size)) (α₀ α₁ : ℕ → ℝ) : Set (RepArgs N (SequenceAverages.N0 D.toSeqDom) i) :=
  {x | x.pairOnSites D Z ∈ layerPairSpace P Ωs j Z α₀ α₁}

variable {D P}

/-- **The arguments of a step lie in the space of several scales**, on a set `Z` in the support of the step, if the representatives do. -/
theorem restrict_mem_layerPairSpace {Y' W : Finset (Site (SequenceAverages.N0 D.toSeqDom))} (hY : Y' = Y.image (Site.cast D.size_eq_N0)) (hZY : Z ⊆ Y)
    (hZW : Z.image (Site.cast D.size_eq_N0) ⊆ W) {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {βd t n' γ₀ B : ℝ}
    {Bo : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {δ : Fin i → ℝ} {𝒟 : Set (RepArgs N (SequenceAverages.N0 D.toSeqDom) i)}
    (h𝒟 : 𝒟 ⊆ layerRead D P Ωs j Z α₀ α₁) {s : BdArgs N C'.size i Y} (hs : BdArgs.cast D.size_eq_N0 hY s ∈ stepDat hG D.toSeqDom W Yt Ys βd t n' γ₀ B Bo δ 𝒟) :
    s.1.restrict hZY ∈ layerPairSpace P Ωs j Z α₀ α₁ := by
  obtain ⟨hJ, x, hx, -, h2, h3, -, h5⟩ := hs
  have hx𝒟 : x ∈ layerRead D P Ωs j Z α₀ α₁ := by
    have k := h5.self_of_nhds
    rw [RepArgs.ofCoords_coords hx.A_mem hx.p_mem h3] at k
    exact h𝒟 k
  have hX := D.ef_preimage_toTorus Z
  have hZ' : ∀ y ∈ RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z), y ∈ Y' ∩ W := fun y hy => by
    have hy' : y ∈ Z.image (Site.cast D.size_eq_N0) := by
      rw [← Finset.mem_coe, Finset.coe_image]
      exact hX ▸ hy
    exact Finset.mem_inter.2 ⟨hY ▸ Finset.image_subset_image hZY hy', hZW hy'⟩
  have hsite : ∀ y ∈ Z, y.cast D.size_eq_N0 ∈ RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z) := fun y hy =>
    (Set.ext_iff.1 hX _).2 (Site.cast_mem_image_cast.2 hy)
  have hbond : ∀ b ∈ bondsIn Z, b.2.cast D.size_eq_N0 ∈ bondsOf (RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z)) b.1 := fun b hb =>
    ⟨hsite _ (mem_bondsIn.1 hb).1, by rw [← Site.cast_add_unit]; exact hsite _ (mem_bondsIn.1 hb).2⟩
  have hYW : ∀ b : bondsIn Z, ((b.1.1, b.1.2.cast D.size_eq_N0) : Fin 4 × Site (SequenceAverages.N0 D.toSeqDom)) ∈ bondsIn (Y' ∩ W) := fun b =>
    mem_bondsIn.2 ⟨hZ' _ (hbond _ b.2).1, hZ' _ (hbond _ b.2).2⟩
  have hYb : ∀ b : bondsIn Z, ((b.1.1, b.1.2.cast D.size_eq_N0) : Fin 4 × Site (SequenceAverages.N0 D.toSeqDom)) ∈ bondsIn Y' := fun b =>
    bondsIn_mono Finset.inter_subset_left (hYW b)
  have hback : ∀ b : bondsIn Z, (⟨_, mem_bondsIn_cast D.size_eq_N0 hY ⟨_, hYb b⟩⟩ : bondsIn Y) = ⟨b.1, bondsIn_mono hZY b.2⟩ := fun b =>
    Subtype.ext (Prod.ext rfl (Site.cast_symm_cast D.size_eq_N0 b.1.2))
  refine PairOn.layerPairSpace_congr hx𝒟 (fun b => ?_) (fun b hb => ?_) fun b => ?_
  · exact (hx.eq_U ⟨_, hYb b⟩ (hYW b)).symm.trans (congrArg s.1.U (hback b))
  · exact (hx.eq_J ⟨_, hYb b⟩ (hYW b) (RepArgs.mem_innerBondsIn_of_isInteriorBond (WalkFamilies.isInteriorBond_mono (fun y hy => Finset.mem_coe.2 (hZ' y hy))
      (isInteriorBond_fineSet_cast hX hb)))).symm.trans (congrArg s.1.J (hback b))
  · exact (congrArg s.1.J (hback b)) ▸ hJ ⟨_, hYb b⟩

/-- **`prop:chain-membership`(ii) near a representative**: if on `Z` the gauge field and the form of a representative are those of a pair with the explicit conditions, whose
second entry is that of the representative at the interior bonds, then near the representative all pairs on `Z` lie in the space of several scales with larger radii. -/
theorem RepArgs.eventually_mem_layerRead (hc : G.carrier ≤ G.complexified) {x : RepArgs N (SequenceAverages.N0 D.toSeqDom) i} (hb : x.IsBase G) (hl : x.LieForms G)
    (hxh : ∀ l μ y, x.h l μ y ∈ G.lieC) {Ωt : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {Ub V : Config N (SequenceAverages.N0 D.toSeqDom)}
    {J A p : Form1 N (SequenceAverages.N0 D.toSeqDom)} {K : Form2 N (SequenceAverages.N0 D.toSeqDom)} {ψ : Form0 N (SequenceAverages.N0 D.toSeqDom)}
    (hE : ExplicitConditions D.toSeqDom G P.βd Ωt j (C'.toTorus Z) d ρ₀ ρ₁ CJ Ub J V A K ψ p) (hg : LayerGauges D.toSeqDom G P.Br Ωt j (C'.toTorus Z) α₀ V)
    (hjk : j ≤ D.toSeqDom.k) (hΩ : ∀ l y, D.toSeqDom.ef (y.cast D.size_eq_N0) ∈ Ωt l ↔ y ∈ Ωs l)
    (hα₀ : ∀ l ≤ j, d l * ρ₀ l < layerFactor P.β j l * α₀ l) (hα₁ : ∀ l ≤ j, d l * ρ₁ l < layerFactor P.β j l * α₁ l)
    (hα₂ : ∀ l ≤ j, d l * (ρ₀ l / CJ) < layerFactor P.β j l * α₀ l) (hd : ∀ l ≤ j, 0 ≤ d l * ρ₀ l)
    (hxU : ∀ μ y, y ∈ bondsOf (RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z)) μ → x.U μ y = V μ y ∧ x.A μ y = A μ y)
    (hxJ : ∀ μ y, IsInteriorBond D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z)) μ y → x.current (aC D.toSeqDom) μ y = J μ y) :
    ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ layerRead D P Ωs j Z α₀ α₁ := by
  have e0 : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hxh
  have cA : ∀ μ y, Continuous fun z : RepCoords hG (SequenceAverages.N0 D.toSeqDom) i => (x.ofCoords z).A μ y := fun μ y =>
    continuous_subtype_val.comp ((continuous_apply y).comp ((continuous_apply μ).comp continuous_fst))
  have cp : ∀ μ y, Continuous fun z : RepCoords hG (SequenceAverages.N0 D.toSeqDom) i => (x.ofCoords z).p μ y := fun μ y =>
    continuous_subtype_val.comp ((continuous_apply y).comp ((continuous_apply μ).comp (continuous_fst.comp continuous_snd)))
  have ev := hE.eventually (z₀ := x.coords hG) (d' := layerFactor P.β j) (ρ₀' := α₀) (ρ₁' := α₁) (CJ' := 1) hα₀ hα₁ (fun l hl => by rw [div_one]; exact hα₂ l hl)
    (𝒰 := fun z => (x.ofCoords z).config (aC D.toSeqDom)) (𝒜 := fun z => (x.ofCoords z).A) (𝓅 := fun z μ y => p μ y + ((x.ofCoords z).p μ y - x.p μ y))
    (𝒥 := fun z => (x.ofCoords z).current (aC D.toSeqDom))
    (fun z μ y => RepArgs.config_mem hG hc (RepArgs.IsBase.ofCoords (T := D.toSeqDom) hb z) (RepArgs.lieForms_ofCoords (T := D.toSeqDom) z) μ y)
    (fun z μ y _ => (z.1 μ y).2)
    (fun z μ y hy => (G.lieCSubmodule hG).add_mem (hE.p_mem μ y hy) ((G.lieCSubmodule hG).sub_mem (z.2.1 μ y).2 (hl.2 μ y)))
    (fun z μ y hy => by
      rw [← (hxU μ y hy).1, mul_smul]
      rfl)
    (fun z μ y hy => by
      have k := (hxJ μ y hy).trans (hE.second μ y hy)
      change Ds2 (aC D.toSeqDom) x.U x.K μ y + D0 (aC D.toSeqDom) x.U x.ψ μ y + x.p μ y = _ at k
      change Ds2 (aC D.toSeqDom) x.U x.K μ y + D0 (aC D.toSeqDom) x.U x.ψ μ y + (x.ofCoords z).p μ y = _
      rw [← add_assoc, ← k]
      abel)
    (fun μ y => (cA μ y).continuousAt) (fun μ y => (continuous_const.add ((cp μ y).sub continuous_const)).continuousAt)
    (fun μ y hy => by rw [e0]; exact (hxU μ y hy).2) (fun μ y hy => by rw [e0, sub_self, add_zero])
  exact ev.mono fun z hz => ⟨_, _, _, hz.isLayerPairRep D hG hjk hΩ hg (fun l hl => (hd l hl).trans (hα₀ l hl).le) (q := (x.ofCoords z).pairOnSites D Z) (fun _ => rfl)
    (fun _ _ => rfl) fun b => (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (WalkFamilies.Ds2_mem_lieC hG _ (fun μ y => hc (hb.U_mem μ y)) hb.K_mem _ _)
      (D0_mem_lieC hG _ (fun μ y => hc (hb.U_mem μ y)) hb.ψ_mem _ _)) (z.2.1 _ _).2⟩

section Good

variable {n : ℕ} {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j}
  {h2 : ∀ j, D.toSeqDom.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ D.toSeqDom.k → ∃ C : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)),
    C ⊆ Lat (ellT D.toSeqDom.L D.toSeqDom.mT) ((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) * sp D.toSeqDom.L D.toSeqDom.k j) ∧
      Ω' j = ⋃ c ∈ C, cell ((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) * sp D.toSeqDom.L D.toSeqDom.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < D.toSeqDom.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty →
    ((R' * D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) * sp D.toSeqDom.L D.toSeqDom.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains D.toSeqDom R' hR' Ω' h0 h1 h2 h3 h4

variable {Q : PairSetting hG (S')} {ρ : StepRadii} {𝓡 : Set (Root (S') N)} {Y' W : Finset (Site (SequenceAverages.N0 D.toSeqDom))}
  {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {t₀ ν₁ γ₀ : ℝ} {Rb : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {rb : BoundaryRadii}
  {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))}
  {ad : Set (Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}

/-- **`prop:chain-membership`(ii) near a joined pair**: near the representatives of a formed pair all representatives have their pairs in the space of several scales, if the
radii of the pair, with its factors, are smaller than those of the space. -/
theorem isGoodAt_layerRead (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N D.toSeqDom.L) {s : PairSize} {P' : PairData (S') N} {F : BaseForms N (S')}
    (hP : (P', F) ∈ formedSet Q ρ 𝓡 s) (hjk : P'.j ≤ D.toSeqDom.k) (hQβ : Q.βd = P.βd) (hQB : Q.Br = P.Br)
    (hΩ : ∀ l x, D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ P'.Ω l ↔ x ∈ Ωs l) (hZX : C'.toTorus Z ⊆ P'.X) (hZW : Z.image (Site.cast D.size_eq_N0) ⊆ Y' ∩ W)
    (hα₀ : ∀ l ≤ P'.j, ρ.factor s P'.j l * ρ.ρ₀ l < layerFactor P.β P'.j l * α₀ l) (hα₁ : ∀ l ≤ P'.j, ρ.factor s P'.j l * ρ.ρ₁ l < layerFactor P.β P'.j l * α₁ l)
    (hα₂ : ∀ l ≤ P'.j, ρ.gaugeFactor s * ρ.ρ₀ l ≤ α₀ l) :
    IsGoodAt Q (layerRead D P Ωs P'.j Z α₀ α₁) Y' W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P' F := by
  intro r f hr hrot hf u hu hur x hx hst hxr hxh hxU
  obtain ⟨⟨r₀, tw, R₁, hF⟩, hE'⟩ := hP
  have hbel := hF.formed.shape.2.1
  have hCJ := hρ.one_le_CJ
  have hX := D.ef_preimage_toTorus Z
  -- the conditions of the pair on `Z`, and those of its transform
  have key : ∀ t : ℕ → ℝ, LayerLe (S := S') P'.Ω P'.Ω P'.j P'.j (C'.toTorus Z) t t := fun t y _ l m hl hm => by
    obtain rfl := (inLayer_le le_rfl hbel.anti (fun _ _ => subset_rfl) hl hm).antisymm (inLayer_le le_rfl hbel.anti (fun _ _ => subset_rfl) hm hl)
    exact ⟨le_rfl, fun _ _ _ _ hT => hT⟩
  have hE₁ : ExplicitConditions (S') G Q.βd P'.Ω P'.j (C'.toTorus Z) (ρ.factor s P'.j) ρ.ρ₀ ρ.ρ₁ ρ.CJ P'.Ub P'.J P'.U F.A F.K F.ψ F.p :=
    hE'.restrict Q.βd_pos.le hbel.zero hZX (key _) (key _) (key _)
  have hE := (ExplicitConditions.of_setDomains hE₁).gauge hG hc hu
  have hfac : ∀ (B : CoverBox) l, 0 ≤ (B.side : ℝ) * a0 D.toSeqDom / sp D.toSeqDom.L D.toSeqDom.k l * P.Br := fun B l =>
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (a0_pos _).le) (Lattices.sp_pos D.toSeqDom.Lpos _).le) P.Br_nonneg
  have hg₁ : LayerGauges D.toSeqDom G P.Br P'.Ω P'.j (C'.toTorus Z) α₀ P'.U := by
    constructor
    · intro l hl B hB
      have k := (hF.explicit.1.box_class l hl B hB).mono (D' := {z | z ∈ B.sites ∧ D.toSeqDom.ef (ofs 0 z) ∈ C'.toTorus Z}) fun z hz => ⟨hz.1, hZX hz.2⟩
      rw [hQB] at k
      exact k.mono_const (mul_le_mul_of_nonneg_left (hα₂ l hl.le) (hfac B l))
    · intro B hB hB'
      have k := (hF.explicit.1.box_top B hB hB').mono (D' := {z | z ∈ B.sites ∧ D.toSeqDom.ef (ofs 0 z) ∈ C'.toTorus Z}) fun z hz => ⟨hz.1, hZX hz.2⟩
      rw [hQB] at k
      exact k.mono_const (mul_le_mul_of_nonneg_left (hα₂ _ le_rfl) (hfac B _))
  have hZ' : ∀ y ∈ RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z), y ∈ Y' ∩ W := fun y hy => hZW (by
    rw [← Finset.mem_coe, Finset.coe_image]
    exact hX ▸ hy)
  have hd : ∀ l ≤ P'.j, 0 ≤ ρ.factor s P'.j l := fun l hl => by have := (hρ.factor_mem s hl).1; linarith only [this]
  rw [hQβ] at hE
  refine RepArgs.eventually_mem_layerRead hc (hx.isBase hxr) ⟨hx.A_mem, hx.p_mem⟩ hxh hE (hg₁.gauge hu) hjk hΩ hα₀ hα₁
    (fun l hl => (mul_le_mul_of_nonneg_left (div_le_self (hρ.ρ₀_nonneg l) hCJ) (hd l hl)).trans_lt (hα₀ l hl)) (fun l hl => mul_nonneg (hd l hl) (hρ.ρ₀_nonneg l))
    (fun μ y hy => hxU μ y ⟨hZX hy.1, hZX hy.2⟩) fun μ y hy => ?_
  have hb1 : ((μ, y) : Fin 4 × Site (SequenceAverages.N0 D.toSeqDom)) ∈ bondsIn (Y' ∩ W) := mem_bondsIn.2 ⟨hZ' _ hy.1.1, hZ' _ hy.1.2⟩
  have hb2 : ((μ, y) : Fin 4 × Site (SequenceAverages.N0 D.toSeqDom)) ∈ innerBondsIn (Y' ∩ W) :=
    RepArgs.mem_innerBondsIn_of_isInteriorBond (WalkFamilies.isInteriorBond_mono (fun z hz => Finset.mem_coe.2 (hZ' z hz)) hy)
  exact (hx.eq_J ⟨(μ, y), bondsIn_mono Finset.inter_subset_left hb1⟩ hb1 hb2).symm.trans (ite_eq_left ⟨hb1, hb2⟩)

end Good

end CoreLean.WilsonLoop

end
