module

public import CoreLean.WilsonLoop.Core.ExplicitConditionsTransport
public import CoreLean.WilsonLoop.Core.ExplicitLayerBounds

/-!
# Our explicit conditions as upstream's `ExplicitConditions` and `LayerGauges`

The explicit conditions (E1)–(E4) of Core `def:evaluation-pairs`
(`Continuum Limit Drafts/BALABAN_CORE.tex`) have two formalisations.  Ours is `IsLayerPairRep`
with the bounds `LayerBounds.explicit ρ₀ ρ₁ C_J d ϑ` (`Core/ExplicitLayerBounds.lean`), on a
`Finset` `X` of fine sites of a cube system, for a pair `PairOn N X`, a gauge field on the bonds of
`X` and a sequence `Ω` of `Finset`s.  Upstream's is the pair of structures `LayerGauges` (the
condition (E2)) and `ExplicitConditions` (the conditions (E1), (E3), (E4)) on a `SeqDom`, for
configurations and forms of the whole fine lattice and sets of the continuum torus
(`Core/ExplicitConditions.lean`, `Core/EvaluationPairs.lean`).  This file shows that the two agree
on the closed unions of the cells of `X` and of the `Ω_l` (`Scales.toTorus`), the configurations
and forms being transported along the equality of the sizes of the lattices
(`Core/ExplicitConditionsTransport.lean`), so that upstream's `prop:membership-step`
(`explicitConditions_step`) applies to our pairs (`Core/ExplicitConditionsStep.lean`).

## Main statements

* `CoreLean.WilsonLoop.layerGauges_toTorus_iff`: upstream's (E2) for a transported configuration
  is ours, `HasLayerGauges`; `CoreLean.WilsonLoop.IsLayerPairRep.layerGauges` reads it off our
  conditions, for any bounds.
* `CoreLean.WilsonLoop.IsLayerPairRep.explicitConditions`: our explicit conditions with the
  bounds `LayerBounds.explicit ρ₀ ρ₁ C_J d ϑ` are upstream's with the factors `d`, for a pair with
  `𝐔 ∈ G^c`; `CoreLean.WilsonLoop.IsLayerPairRep.of_explicitConditions` conversely, with the forms
  `SecondEntryForms.offDiag`, and `IsLayerPairRep.of_explicitConditions_cast` for forms of
  upstream's lattice; `IsLayerPairRep.explicitConditions_seqDom`,
  `IsLayerPairRep.of_explicitConditions_seqDom` on `C.seqDom`.
* `CoreLean.WilsonLoop.isLayerPairRep_explicit_iff`: for a pair with `𝐔 ∈ G^c`, our explicit
  conditions hold for some form and forms of the second entry if and only if `𝐉 ∈ 𝔤^c` and
  upstream's (E2) and (E1), (E3), (E4) do; `CoreLean.WilsonLoop.isLayerPairRep_explicit_iff_seqDom`
  on `C.seqDom`, where our parameters carry upstream's `PairSetting`.

## Implementation notes

* **The diagonal of `K`.**  Our `IsFormOf` asks `K` to be antisymmetric at every plaquette
  `p_{μν}(x)` of `X`, also for `μ = ν`, so that `K_{μμ} = 0` there; upstream's conditions read `K`
  only for `μ ≠ ν`.  The second entry `D^*_U K` does not read the diagonal (`Ds2_offDiag`), so the
  forms of upstream's conditions give ours once the diagonal is set to `0`
  (`SecondEntryForms.offDiag`), for nonnegative bounds.
* **The second entry off the interior bonds.**  Our `IsLayerPairRep` asks `𝐉 ∈ 𝔤^c` at every bond
  of `X` (`J_mem`), upstream's `ExplicitConditions` only through `𝐉 = D^*_U K + D_U ψ + p` at the
  interior bonds; the equivalence lists it on the right.  Upstream's `pair_mem` (`𝐔 ∈ G^c` at every
  bond of the lattice) is the hypothesis `𝐔 ∈ G^c` on the bonds of `X`, the configuration being
  continued by `1`.

## References

* Core `def:evaluation-pairs`, `def:pair-space-layers`, `def:local-divergence-form`, `eq:holder`,
  `prop:membership-step`.
-/

@[expose] public section

open Finset Complex

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths
  Blocks LayerBounds

/-! ### The bridge -/

section Bridge

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq C.toScales C.eM he R) {G : GaugeGroup N} {βd Br : ℝ}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X}
  {U : SupportField G X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
  {ρ₀ ρ₁ d : ℕ → ℝ} {CJ ϑ : ℝ}

/-- **Upstream's condition (E2) is ours** (`HasLayerGauges`, the condition (ii) of
`def:pair-space-layers`) on the closed unions of the cells (Core `def:evaluation-pairs`(E2)): the
gauges of a transported configuration on the cubes of the classes of the indices `i < j` of the
transported sequence and on the cubes of the scale `j` in `Ω_j`, with the radii `r_i`, are those of
the configuration. -/
theorem layerGauges_toTorus_iff {r : ℕ → ℝ} {V : Config N C.size} :
    LayerGauges D.toSeqDom G Br (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) r
        (V.cast D.size_eq_N0) ↔ HasLayerGauges C G Br Ω j X r V := by
  have hmem {Y : Finset (Site C.size)} {Y' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
      (hY : D.toSeqDom.ef ⁻¹' Y' = Site.cast D.size_eq_N0 '' (Y : Set (Site C.size)))
      (z : Fin 4 → ℤ) : D.toSeqDom.ef (ofs 0 z) ∈ Y' ↔ ofs 0 z ∈ Y := by
    rw [ofs_zero_eq_cast D.size_eq_N0]
    exact (Set.ext_iff.1 hY _).trans Site.cast_mem_image_cast
  have hset {Y' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
      (hY : D.toSeqDom.ef ⁻¹' Y' = Site.cast D.size_eq_N0 '' (X : Set (Site C.size)))
      (B : CoverBox) :
      {z | z ∈ B.sites ∧ D.toSeqDom.ef (ofs 0 z) ∈ Y'} = {z | z ∈ B.sites ∧ ofs 0 z ∈ X} := by
    ext z
    exact and_congr_right fun _ ↦ hmem hY z
  have hclass (B : CoverBox) (m : ℕ) :
      B.IsClassCube (C.L ^ (C.eM + m)) (fun l ↦ sitesOf D.toSeqDom (C.toTorus (Ω l))) m ↔
        B.IsClassCube (C.L ^ (C.eM + m)) Ω m :=
    CoverBox.isClassCube_cast_iff D.size_eq_N0 (fun l ↦ D.coe_sitesOf_toTorus (Ω l)) B _ m
  have htop {Y' : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
      (hY : D.toSeqDom.ef ⁻¹' Y' = Site.cast D.size_eq_N0 '' (Ω j : Set (Site C.size)))
      (B : CoverBox) :
      (∀ z ∈ B.sites, D.toSeqDom.ef (ofs 0 z) ∈ Y') ↔ ∀ z ∈ B.sites, ofs 0 z ∈ Ω j :=
    forall₂_congr fun z _ ↦ hmem hY z
  have hX := D.ef_preimage_toTorus X
  have hΩj := D.ef_preimage_toTorus (Ω j)
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun m hm B hB ↦ ?_, fun B hB hΩ ↦ ?_⟩
    · have := h₁ m hm B ((hclass B m).2 hB)
      rwa [hset hX, hasGaugeOn_cast_iff, D.a0_toSeqDom, D.sp_toSeqDom] at this
    · have := h₂ B hB ((htop hΩj B).2 hΩ)
      rwa [hset hX, hasGaugeOn_cast_iff, D.a0_toSeqDom, D.sp_toSeqDom] at this
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun m hm B hB ↦ ?_, fun B hB hΩ ↦ ?_⟩
    · rw [hset hX, hasGaugeOn_cast_iff, D.a0_toSeqDom, D.sp_toSeqDom]
      exact h₁ m hm B ((hclass B m).1 hB)
    · rw [hset hX, hasGaugeOn_cast_iff, D.a0_toSeqDom, D.sp_toSeqDom]
      exact h₂ B hB ((htop hΩj B).1 hΩ)

/-- **The gauges on the cubes of our conditions are upstream's (E2)** (Core
`def:evaluation-pairs`(E2)), with the radii `bd.box`, for any bounds `bd`. -/
theorem IsLayerPairRep.layerGauges {bd : LayerBounds}
    (h : IsLayerPairRep C G βd Br Ω j bd q U A' F) :
    LayerGauges D.toSeqDom G Br (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) bd.box
      ((U.extend 1).toConfig.cast D.size_eq_N0) :=
  (layerGauges_toTorus_iff D).2 h.toHasLayerGauges

/-- The number `a₀` of upstream's differences on `D.toSeqDom` is the spacing of `C`. -/
theorem DomainSeq.aC_toSeqDom : PairConcrete.aC D.toSeqDom = (C.spacing 0 : ℂ) := by
  rw [PairConcrete.aC, D.a0_toSeqDom]

/-- **Our explicit conditions are upstream's** (Core `def:evaluation-pairs`(E1), (E3), (E4)): on
the closed unions of the cells of `X` and of the domains `Ω_l`, a complex pair with our explicit
conditions with the bounds `LayerBounds.explicit ρ₀ ρ₁ C_J d ϑ`, its form `A'` and its forms
`(K, ψ, p)`, satisfies upstream's `ExplicitConditions` with the factors `d`, for the transported
configuration, second entry, gauge field and forms. -/
theorem IsLayerPairRep.explicitConditions
    (h : IsLayerPairRep C G βd Br Ω j (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ) q U A' F)
    (hq : ∀ b, q.U b ∈ G.complexified) :
    ExplicitConditions D.toSeqDom G βd (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) d ρ₀ ρ₁ CJ
      (q.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 q.toForm)
      ((U.extend 1).toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A')
      (F.cast D.size_eq_N0).K (F.cast D.size_eq_N0).ψ (F.cast D.size_eq_N0).p := by
  have hX := D.ef_preimage_toTorus X
  set e := D.size_eq_N0
  -- the layers of the sites of `X`
  have hlayer {i : ℕ} {x : Site C.size} (hx : x ∈ X)
      (hy : InLayer D.toSeqDom (fun l ↦ C.toTorus (Ω l)) j i (x.cast e)) :
      i ≤ j ∧ x ∈ layerOf Ω j X i :=
    (D.inLayer_toTorus_iff hx).1 hy
  refine
    { rep := fun μ y hy ↦ ?_
      real_mem := fun μ y ↦ ?_
      pair_mem := fun μ y ↦ ?_
      form_mem := fun μ y hy ↦ ?_
      plaq_real := fun i y hy μ ν hne hp ↦ ?_
      plaq_pair := fun i y hy μ ν hne hp ↦ ?_
      form_sup := fun i y hy μ hb ↦ ?_
      form_grad := fun i y hy μ ν hp ↦ ?_
      K_mem := fun μ ν y _ hp ↦ ?_
      ψ_mem := fun y hy ↦ ?_
      p_mem := fun μ y hy ↦ ?_
      K_skew := fun μ ν y _ hp ↦ ?_
      second := fun μ y hy ↦ ?_
      K_sup := fun i y hy μ ν _ hp ↦ ?_
      K_holder := fun i y hy μ ν y' γ hne hB hyy hd hγ ↦ ?_
      ψ_sup := fun i y hy hyX ↦ ?_
      ψ_holder := fun i y hy y' γ hB hyy hd hγ ↦ ?_
      p_sup := fun i y hy μ hb ↦ ?_ }
  all_goals try obtain ⟨x', rfl⟩ := Site.cast_surjective e y'
  all_goals obtain ⟨x, rfl⟩ := Site.cast_surjective e y
  · -- (E1) `𝐔 = e^{ia₀A'}U` on the bonds of `X`
    have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
    rw [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast,
      D.aC_toSeqDom, q.toConfig_of_mem (b := (μ, x)) hb,
      SupportField.toConfig_extend_of_mem U (b := (μ, x)) hb]
    exact h.eq ⟨(μ, x), hb⟩
  · rw [Config.cast_apply_cast]
    exact ((U.extend 1) μ x).2
  · rw [Config.cast_apply_cast]
    exact PairOn.toConfig_mem hq μ x
  · rw [Form1.cast_apply_cast]
    exact h.form_mem _ ((cast_mem_bondsOf_fineSet_iff hX).1 hy)
  · -- (E1) the plaquettes of the real part
    have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    obtain ⟨hij, hl⟩ := hlayer (hpx (mem_plaqCorners_self x μ ν)) hy
    rw [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
    have := h.plaq_le i hij x μ ν hne hpx hl
    rwa [coe_plaqDev] at this
  · -- (E1) the plaquettes of the pair
    have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    obtain ⟨hij, hl⟩ := hlayer (hpx (mem_plaqCorners_self x μ ν)) hy
    rw [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
    exact h.plaq_pair_le i hij x μ ν hne hpx hl
  · -- (E3) the form
    have hb' := (cast_mem_bondsOf_fineSet_iff hX).1 hb
    obtain ⟨hij, hl⟩ := hlayer (mem_bondsIn.1 hb').1 hy
    rw [Form1.cast_apply_cast, D.sp_toSeqDom]
    exact h.form_le i hij (μ, x) hb' hl
  · -- (E3) the gradient of the form
    have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    obtain ⟨hij, hl⟩ := hlayer (hpx (mem_plaqCorners_self x μ ν)) hy
    rw [D.sp_toSeqDom, D.aC_toSeqDom]
    change C.spacing i ^ 2 * ‖Dfw _ _ μ (Form1.cast e A' ν) (x.cast e)‖ ≤ _
    rw [Dfw_cast]
    exact h.grad_le i hij x hl μ ν hpx
  · rw [SecondEntryForms.cast_K_apply_cast]
    exact h.forms.K_mem x μ ν ((plaqIn_fineSet_cast_iff hX).1 hp)
  · obtain ⟨x, hx, e'⟩ : x.cast e ∈ Site.cast e '' (X : Set (Site C.size)) := hX ▸ hy
    obtain rfl := Site.cast_injective e e'
    rw [SecondEntryForms.cast_ψ_apply_cast]
    exact h.forms.ψ_mem x hx
  · rw [SecondEntryForms.cast_p_apply_cast]
    exact h.forms.p_mem _ ((isInteriorBond_fineSet_cast_iff hX).1 hy)
  · rw [SecondEntryForms.cast_K_apply_cast, SecondEntryForms.cast_K_apply_cast]
    exact h.forms.K_antisymm x μ ν ((plaqIn_fineSet_cast_iff hX).1 hp)
  · -- (E4) `𝐉 = D^*_U K + D_U ψ + p` at the interior bonds
    have hb := (isInteriorBond_fineSet_cast_iff hX).1 hy
    rw [Form1.cast_apply_cast, q.toForm_of_mem (innerBondsIn_subset_bondsIn X hb),
      h.forms.eq _ hb, D.aC_toSeqDom, SecondEntryForms.Ds2_cast_apply_cast,
      SecondEntryForms.D0_cast_apply_cast, SecondEntryForms.cast_p_apply_cast]
  · -- (E4) `a_i² ‖K‖_∞`
    have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    obtain ⟨hij, hl⟩ := hlayer (hpx (mem_plaqCorners_self x μ ν)) hy
    rw [SecondEntryForms.cast_K_apply_cast, D.sp_toSeqDom, ← explicit_size_eq_mul_div]
    exact (h.size i hij).K_le x hl μ ν hpx
  · -- (E4) `a_i² ‖K‖^{(i)}_{β,X}`
    have h0 (q : Fin 4 × Fin 4) : (0 : Fin 4 → ℤ) ∈ squareOffsets q.1 q.2 := by
      simp [squareOffsets]
    obtain ⟨hij, hl⟩ := hlayer (D.mem_of_pairBox_subset_toTorus (h0 (μ, ν)) hB) hy
    have hK := (h.size i hij).K_holder
    rw [plaqCell_eq_squareOffsets] at hK
    rw [D.sp_toSeqDom, ← le_div_iff₀' (pow_pos (C.spacing_pos i) 2), ← explicit_size_eq_mul_div]
    exact D.holderTerm_le_of_holderBoundOn h0 (g := fun q ↦ (F.cast e).K q.1 q.2)
      (fun q x ↦ SecondEntryForms.cast_K_apply_cast e F _ _ x) hK (μ, ν) hB hl hyy hd hγ
  · -- (E4) `a_i² ‖ψ‖_∞`
    obtain ⟨x, hx, e'⟩ : x.cast e ∈ Site.cast e '' (X : Set (Site C.size)) := hX ▸ hyX
    obtain rfl := Site.cast_injective e e'
    obtain ⟨hij, hl⟩ := hlayer hx hy
    rw [SecondEntryForms.cast_ψ_apply_cast, D.sp_toSeqDom, ← explicit_size_eq_mul_div]
    exact (h.size i hij).ψ_le x hl hx
  · -- (E4) `a_i² ‖ψ‖^{(i)}_{β,X}`
    have h0 : (0 : Fin 4 → ℤ) ∈ siteOffsets := by simp [siteOffsets]
    obtain ⟨hij, hl⟩ := hlayer (D.mem_of_pairBox_subset_toTorus h0 hB) hy
    have hψ := (h.size i hij).ψ_holder
    rw [siteCell_eq_siteOffsets] at hψ
    rw [D.sp_toSeqDom, ← le_div_iff₀' (pow_pos (C.spacing_pos i) 2), ← explicit_size_eq_mul_div]
    exact D.holderTerm_le_of_holderBoundOn (fun _ ↦ h0) (g := fun _ ↦ (F.cast e).ψ)
      (fun _ x ↦ SecondEntryForms.cast_ψ_apply_cast e F x) hψ () hB hl hyy hd hγ
  · -- (E4) `a_i³ ‖p‖_∞`
    have hb' := (isInteriorBond_fineSet_cast_iff hX).1 hb
    obtain ⟨hij, hl⟩ := hlayer (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb')).1 hy
    rw [SecondEntryForms.cast_p_apply_cast, D.sp_toSeqDom, ← explicit_size_eq_mul_div]
    exact (h.size i hij).p_le (μ, x) hb' hl

/-- **Upstream's explicit conditions are ours** (Core `def:evaluation-pairs`): on the closed unions
of the cells, a pair whose transported configuration, second entry and gauge field satisfy
upstream's (E2) with the radii `ϑρ₀` and upstream's (E1), (E3), (E4) with the factors `d`, for a
transported form `A'` and transported forms `(K, ψ, p)`, and whose second entry lies in `𝔤^c`,
satisfies our explicit conditions with the bounds `LayerBounds.explicit ρ₀ ρ₁ C_J d ϑ` (if they are
nonnegative), with the form `A'` and the forms with the diagonal of `K` set to `0`. -/
theorem IsLayerPairRep.of_explicitConditions
    (hE : ExplicitConditions D.toSeqDom G βd (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) d ρ₀ ρ₁ CJ
      (q.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 q.toForm)
      ((U.extend 1).toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A')
      (F.cast D.size_eq_N0).K (F.cast D.size_eq_N0).ψ (F.cast D.size_eq_N0).p)
    (hG : LayerGauges D.toSeqDom G Br (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X)
      (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).box ((U.extend 1).toConfig.cast D.size_eq_N0))
    (hJ : ∀ b, q.J b ∈ G.lieC) (hbd : (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).NonnegUpTo j) :
    IsLayerPairRep C G βd Br Ω j (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ) q U A' F.offDiag := by
  have hX := D.ef_preimage_toTorus X
  set e := D.size_eq_N0
  have hin {i : ℕ} (hi : i ≤ j) {x : Site C.size} (hl : x ∈ layerOf Ω j X i) :
      InLayer D.toSeqDom (fun l ↦ C.toTorus (Ω l)) j i (x.cast e) :=
    (D.inLayer_toTorus_iff (layerOf_subset Ω j X i hl)).2 ⟨hi, hl⟩
  have hfine {x : Site C.size} (hx : x ∈ X) : x.cast e ∈ fineSet D.toSeqDom (C.toTorus X) :=
    (Set.ext_iff.1 hX _).2 (Site.cast_mem_image_cast.2 hx)
  have hoff (μ ν : Fin 4) (x : Site C.size) :
      (F.cast e).offDiag.K μ ν (x.cast e) = F.offDiag.K μ ν x := by
    by_cases hμν : μ = ν
    · subst hμν
      simp
    · rw [SecondEntryForms.offDiag_K_of_ne _ hμν, SecondEntryForms.offDiag_K_of_ne _ hμν,
        SecondEntryForms.cast_K_apply_cast]
  obtain ⟨hbox₁, hbox₂⟩ := (layerGauges_toTorus_iff D).1 hG
  refine
    { eq := fun b ↦ ?_
      forms := ⟨fun x μ ν hp ↦ ?_, fun x μ ν hp ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
      J_mem := hJ
      plaq_le := fun m hm x μ ν hne hp hl ↦ ?_
      plaq_pair_le := fun m hm x μ ν hne hp hl ↦ ?_
      size := fun m hm ↦ ⟨fun x hl μ ν hp ↦ ?_, ?_, fun x hl hx ↦ ?_, ?_, fun b hb hl ↦ ?_⟩
      box_class := hbox₁
      box_top := hbox₂
      form_mem := fun b hb ↦ ?_
      form_le := fun m hm b hb hl ↦ ?_
      grad_le := fun m hm x hl μ ν hp ↦ ?_ }
  · -- (E1) `𝐔 = e^{ia₀A'}U` on the bonds of `X`
    obtain ⟨⟨μ, x⟩, hb⟩ := b
    have := hE.rep μ (x.cast e) ((cast_mem_bondsOf_fineSet_iff hX).2 hb)
    rwa [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast,
      D.aC_toSeqDom, q.toConfig_of_mem (b := (μ, x)) hb,
      SupportField.toConfig_extend_of_mem U (b := (μ, x)) hb] at this
  · by_cases hμν : μ = ν
    · subst hμν
      simpa using GaugeGroup.lie_subset_lieC G.zero_mem_lie
    · have := hE.K_mem μ ν (x.cast e) hμν ((plaqIn_fineSet_cast_iff hX).2 hp)
      rwa [SecondEntryForms.cast_K_apply_cast, ← SecondEntryForms.offDiag_K_of_ne _ hμν] at this
  · by_cases hμν : μ = ν
    · subst hμν
      simp
    · have := hE.K_skew μ ν (x.cast e) hμν ((plaqIn_fineSet_cast_iff hX).2 hp)
      rwa [SecondEntryForms.cast_K_apply_cast, SecondEntryForms.cast_K_apply_cast,
        ← SecondEntryForms.offDiag_K_of_ne _ hμν,
        ← SecondEntryForms.offDiag_K_of_ne _ (Ne.symm hμν)] at this
  · have := hE.ψ_mem (x.cast e) (hfine hx)
    rwa [SecondEntryForms.cast_ψ_apply_cast] at this
  · have := hE.p_mem b.1 (b.2.cast e) ((isInteriorBond_fineSet_cast_iff hX).2 hb)
    rwa [SecondEntryForms.cast_p_apply_cast] at this
  · -- (E4) `𝐉 = D^*_U K + D_U ψ + p` at the interior bonds
    have := hE.second b.1 (b.2.cast e) ((isInteriorBond_fineSet_cast_iff hX).2 hb)
    rw [Form1.cast_apply_cast, q.toForm_of_mem (innerBondsIn_subset_bondsIn X hb),
      D.aC_toSeqDom, SecondEntryForms.Ds2_cast_apply_cast,
      SecondEntryForms.D0_cast_apply_cast, SecondEntryForms.cast_p_apply_cast] at this
    rw [SecondEntryForms.Ds2_offDiag, SecondEntryForms.offDiag_ψ, SecondEntryForms.offDiag_p]
    exact this
  · -- (E1) the plaquettes of the real part
    have := hE.plaq_real m (x.cast e) (hin hm hl) μ ν hne ((plaqIn_fineSet_cast_iff hX).2 hp)
    rw [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom] at this
    rw [coe_plaqDev]
    exact this
  · -- (E1) the plaquettes of the pair
    have := hE.plaq_pair m (x.cast e) (hin hm hl) μ ν hne ((plaqIn_fineSet_cast_iff hX).2 hp)
    rwa [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom] at this
  · -- (E4) `a_m² ‖K‖_∞`
    by_cases hμν : μ = ν
    · subst hμν
      simpa using (hbd m hm).2.1
    · have := hE.K_sup m (x.cast e) (hin hm hl) μ ν hμν ((plaqIn_fineSet_cast_iff hX).2 hp)
      rwa [SecondEntryForms.cast_K_apply_cast, D.sp_toSeqDom, ← explicit_size_eq_mul_div,
        ← SecondEntryForms.offDiag_K_of_ne _ hμν] at this
  · -- (E4) `a_m² ‖K‖^{(m)}_{β,X}`
    rw [plaqCell_eq_squareOffsets]
    refine (D.holderBoundOn_iff_holderTerm_le (O := fun q : Fin 4 × Fin 4 ↦ squareOffsets q.1 q.2)
      (fun q ↦ by simp [squareOffsets]) (f := fun q ↦ F.offDiag.K q.1 q.2)
      (g := fun q ↦ (F.cast e).offDiag.K q.1 q.2) (fun q x ↦ hoff q.1 q.2 x)).2 ?_
    rintro ⟨μ, ν⟩ x x' γ hl hB hne hd hγ
    dsimp only
    by_cases hμν : μ = ν
    · subst hμν
      simpa [Ad] using div_nonneg (hbd m hm).2.1 (pow_pos (C.spacing_pos m) 2).le
    · rw [SecondEntryForms.offDiag_K_of_ne _ hμν, SecondEntryForms.offDiag_K_of_ne _ hμν]
      have := hE.K_holder m (x.cast e) (hin hm hl) μ ν (x'.cast e) γ hμν hB hne hd hγ
      rwa [D.sp_toSeqDom, ← le_div_iff₀' (pow_pos (C.spacing_pos m) 2),
        ← explicit_size_eq_mul_div] at this
  · -- (E4) `a_m² ‖ψ‖_∞`
    have := hE.ψ_sup m (x.cast e) (hin hm hl) (hfine hx)
    rwa [SecondEntryForms.cast_ψ_apply_cast, D.sp_toSeqDom, ← explicit_size_eq_mul_div] at this
  · -- (E4) `a_m² ‖ψ‖^{(m)}_{β,X}`
    rw [siteCell_eq_siteOffsets]
    refine (D.holderBoundOn_iff_holderTerm_le (O := fun _ : Unit ↦ siteOffsets)
      (fun _ ↦ by simp [siteOffsets]) (f := fun _ ↦ F.offDiag.ψ) (g := fun _ ↦ (F.cast e).ψ)
      (fun _ x ↦ SecondEntryForms.cast_ψ_apply_cast e F x)).2 ?_
    rintro - x x' γ hl hB hne hd hγ
    have := hE.ψ_holder m (x.cast e) (hin hm hl) (x'.cast e) γ hB hne hd hγ
    rwa [D.sp_toSeqDom, ← le_div_iff₀' (pow_pos (C.spacing_pos m) 2),
      ← explicit_size_eq_mul_div] at this
  · -- (E4) `a_m³ ‖p‖_∞`
    have := hE.p_sup m (b.2.cast e) (hin hm hl) b.1 ((isInteriorBond_fineSet_cast_iff hX).2 hb)
    rwa [SecondEntryForms.cast_p_apply_cast, D.sp_toSeqDom, ← explicit_size_eq_mul_div] at this
  · -- (E3) the form
    have := hE.form_mem b.1 (b.2.cast e) ((cast_mem_bondsOf_fineSet_iff hX).2 hb)
    rwa [Form1.cast_apply_cast] at this
  · have := hE.form_sup m (b.2.cast e) (hin hm hl) b.1 ((cast_mem_bondsOf_fineSet_iff hX).2 hb)
    rwa [Form1.cast_apply_cast, D.sp_toSeqDom] at this
  · have := hE.form_grad m (x.cast e) (hin hm hl) μ ν ((plaqIn_fineSet_cast_iff hX).2 hp)
    rw [D.sp_toSeqDom, D.aC_toSeqDom] at this
    change C.spacing m ^ 2 * ‖Dfw _ _ μ (Form1.cast e A' ν) (x.cast e)‖ ≤ _ at this
    rwa [Dfw_cast] at this


/-- `IsLayerPairRep.of_explicitConditions` for forms `A'`, `(K, ψ, p)` of the lattice of
`D.toSeqDom`, with our (E2): the forms of the pair are those transported back. -/
theorem IsLayerPairRep.of_explicitConditions_cast
    {A' : Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {F : SecondEntryForms N (SequenceAverages.N0 D.toSeqDom)}
    (hE : ExplicitConditions D.toSeqDom G βd (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) d ρ₀ ρ₁ CJ
      (q.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 q.toForm)
      ((U.extend 1).toConfig.cast D.size_eq_N0) A' F.K F.ψ F.p)
    (hG : HasLayerGauges C G Br Ω j X (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).box
      (U.extend 1).toConfig)
    (hJ : ∀ b, q.J b ∈ G.lieC) (hbd : (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).NonnegUpTo j) :
    IsLayerPairRep C G βd Br Ω j (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ) q U
      (Form1.cast D.size_eq_N0.symm A') (F.cast D.size_eq_N0.symm).offDiag := by
  refine IsLayerPairRep.of_explicitConditions D ?_ ((layerGauges_toTorus_iff D).2 hG) hJ hbd
  have hF : ∀ {a b : ℕ} (h : a = b) (F : SecondEntryForms N b), (F.cast h.symm).cast h = F := by
    rintro a _ rfl F
    rfl
  rw [Form1.cast_cast, Form1.cast_rfl, hF]
  exact hE
/-- **Our explicit conditions are upstream's (E1)–(E4)** (Core `def:evaluation-pairs`): a pair with
`𝐔 ∈ G^c` satisfies our explicit conditions with the nonnegative bounds
`LayerBounds.explicit ρ₀ ρ₁ C_J d ϑ`, for some form `A'` and forms of the second entry, if and only
if its second entry lies in `𝔤^c` at the bonds of `X` and, on the closed unions of the cells, its
transported configuration, second entry and gauge field satisfy upstream's (E2) with the radii
`ϑρ₀` and upstream's (E1), (E3), (E4) with the factors `d` for some form and forms. -/
theorem isLayerPairRep_explicit_iff (hq : ∀ b, q.U b ∈ G.complexified)
    (hbd : (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).NonnegUpTo j) :
    (∃ A' F, IsLayerPairRep C G βd Br Ω j (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ) q U A' F) ↔
      (∀ b, q.J b ∈ G.lieC) ∧
        LayerGauges D.toSeqDom G Br (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X)
          (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).box ((U.extend 1).toConfig.cast D.size_eq_N0) ∧
        ∃ A' K ψ p, ExplicitConditions D.toSeqDom G βd (fun l ↦ C.toTorus (Ω l)) j
          (C.toTorus X) d ρ₀ ρ₁ CJ (q.toConfig.cast D.size_eq_N0)
          (Form1.cast D.size_eq_N0 q.toForm) ((U.extend 1).toConfig.cast D.size_eq_N0)
          A' K ψ p := by
  constructor
  · rintro ⟨A', F, h⟩
    exact ⟨h.J_mem, h.layerGauges D, _, _, _, _, h.explicitConditions D hq⟩
  · rintro ⟨hJ, hG, A', K, ψ, p, hE⟩
    exact ⟨_, _, IsLayerPairRep.of_explicitConditions_cast D (F := ⟨K, ψ, p⟩) hE
      ((layerGauges_toTorus_iff D).1 hG) hJ hbd⟩

/-- **Our explicit conditions are upstream's on the torus of the cube system** (Core
`def:evaluation-pairs`(E1)–(E4)): `isLayerPairRep_explicit_iff` on `C.seqDom`, the sequence of
domains on which our parameters of the spaces of pairs carry upstream's `PairSetting`
(`CorePairSetting.pair`). -/
theorem isLayerPairRep_explicit_iff_seqDom (hq : ∀ b, q.U b ∈ G.complexified)
    (hbd : (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).NonnegUpTo j) :
    (∃ A' F, IsLayerPairRep C G βd Br Ω j (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ) q U A' F) ↔
      (∀ b, q.J b ∈ G.lieC) ∧
        LayerGauges C.seqDom G Br (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X)
          (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).box ((U.extend 1).toConfig.cast C.size_eq_N0) ∧
        ∃ A' K ψ p, ExplicitConditions C.seqDom G βd (fun l ↦ C.toTorus (Ω l)) j
          (C.toTorus X) d ρ₀ ρ₁ CJ (q.toConfig.cast C.size_eq_N0)
          (Form1.cast C.size_eq_N0 q.toForm) ((U.extend 1).toConfig.cast C.size_eq_N0)
          A' K ψ p :=
  isLayerPairRep_explicit_iff (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _))
    hq hbd

/-- `IsLayerPairRep.explicitConditions` on `C.seqDom`, where our parameters carry upstream's
`PairSetting`. -/
theorem IsLayerPairRep.explicitConditions_seqDom
    (h : IsLayerPairRep C G βd Br Ω j (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ) q U A' F)
    (hq : ∀ b, q.U b ∈ G.complexified) :
    ExplicitConditions C.seqDom G βd (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) d ρ₀ ρ₁ CJ
      (q.toConfig.cast C.size_eq_N0) (Form1.cast C.size_eq_N0 q.toForm)
      ((U.extend 1).toConfig.cast C.size_eq_N0) (Form1.cast C.size_eq_N0 A')
      (F.cast C.size_eq_N0).K (F.cast C.size_eq_N0).ψ (F.cast C.size_eq_N0).p :=
  h.explicitConditions (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) hq

/-- `IsLayerPairRep.of_explicitConditions` on `C.seqDom`, for forms `A'`, `(K, ψ, p)` of the
lattice of `C.seqDom`, with our (E2). -/
theorem IsLayerPairRep.of_explicitConditions_seqDom
    {A' : Form1 N (SequenceAverages.N0 C.seqDom)}
    {F : SecondEntryForms N (SequenceAverages.N0 C.seqDom)}
    (hE : ExplicitConditions C.seqDom G βd (fun l ↦ C.toTorus (Ω l)) j (C.toTorus X) d ρ₀ ρ₁ CJ
      (q.toConfig.cast C.size_eq_N0) (Form1.cast C.size_eq_N0 q.toForm)
      ((U.extend 1).toConfig.cast C.size_eq_N0) A' F.K F.ψ F.p)
    (hG : HasLayerGauges C G Br Ω j X (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).box
      (U.extend 1).toConfig)
    (hJ : ∀ b, q.J b ∈ G.lieC) (hbd : (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ).NonnegUpTo j) :
    IsLayerPairRep C G βd Br Ω j (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ) q U
      (Form1.cast C.size_eq_N0.symm A') (F.cast C.size_eq_N0.symm).offDiag :=
  of_explicitConditions_cast (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) hE
    hG hJ hbd

end Bridge

end WilsonLoop

end CoreLean
