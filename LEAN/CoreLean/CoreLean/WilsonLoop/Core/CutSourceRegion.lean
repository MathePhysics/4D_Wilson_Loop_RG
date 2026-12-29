module

public import CoreLean.ParamZUniv
public import CoreLean.WilsonLoop.Core.SourceFormsDecay
public import CoreLean.WilsonLoop.Core.WalkParameterBound

/-!
# The source of the third field lies in the core of its domain

The source of the third field of the chain is supported on the sites of `𝒲₂` and those within
`11M_ca_h` of it.  The bound of Core `lem:cut-source-size` uses that this set lies in `Z(σ₁)` for
every `σ₁`: "a walk cube containing any of these sites has its ninth enlargement within `11M_wa_n`
of the site, hence in the centre of the third field".  This file proves it for the components in the
domain of the field, and gives the decay of the source term from this set.

## Main definitions

* `SecondEntryForms.restrictSites`: forms continued by `0` off a set of sites.

## Main statements

* `ParameterFamilies.ef_mem_ZSigma_of_forall_dinf_le`: a site is in `Z(σ)` if the sites within
  `11M_wa_n` of it are in `Y(σ)`.
* `Label.IsSmallOld.distGE_oldNbhd_three_compl`: five layers of cubes separate `W_h^{∼3}` from the
  complement of `X^{∼-2}`.
* `Label.siteNbhd_chainNbhd_two_subset_cutSourceNbhd`: the sites within `11M_ca_h` of `𝒲₂` lie in
  `N_𝒲`.
* `Label.AreSmallOld.mem_cubeCore_of_mem_cutSourceNbhd`: `N_𝒲` lies in `Z(σ₁)`, on the cubes of the
  field.
* `DomainSeq.decaysFrom_cubeForce_of_forall_mem`: the decay of the source term for forms which
  vanish outside `𝒩` on the cubes of the field.
* `Label.AreSmallOld.decaysFrom_cubeForce_cutSourceNbhd`: the decay of the source term of the third
  field from `N_𝒲`, for a source with bounded forms which vanish outside `N_𝒲`.

## Implementation notes

* **The components outside the domain.**  The third field of a body lives on the cubes of the domain
  of one component `X`, while `𝒲₂` is a union over all treated components.  The sites of `S` at the
  others lie outside the cubes of the field.  They are not in `Z(σ₁)`, and the field does not read
  the source there, so the forms are continued by `0` from the cubes of the field.

## References

* Core `lem:cut-source-size`, `lem:reduced-regions`, `def:chain-fields`,
  `prop:parameter-field`(viii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ}

/-! ### Forms continued by zero off a set of sites -/

namespace SecondEntryForms

/-- **Forms continued by `0` off the sites of `X`.** -/
def restrictSites {m : ℕ} (F : SecondEntryForms N m) (X : Finset (Site m)) : SecondEntryForms N m :=
  ⟨fun μ ν x ↦ if x ∈ X then F.K μ ν x else 0, fun x ↦ if x ∈ X then F.ψ x else 0,
    fun μ x ↦ if x ∈ X then F.p μ x else 0⟩

variable {m : ℕ} {F : SecondEntryForms N m} {X : Finset (Site m)} {x : Site m}

@[simp]
theorem restrictSites_K_of_mem (hx : x ∈ X) (μ ν : Fin 4) :
    (F.restrictSites X).K μ ν x = F.K μ ν x := ite_eq_left hx

@[simp]
theorem restrictSites_ψ_of_mem (hx : x ∈ X) : (F.restrictSites X).ψ x = F.ψ x := ite_eq_left hx

@[simp]
theorem restrictSites_p_of_mem (hx : x ∈ X) (μ : Fin 4) :
    (F.restrictSites X).p μ x = F.p μ x := ite_eq_left hx

/-- The continued forms vanish off `X`, and where the forms do. -/
theorem restrictSites_eq_zero (h : x ∈ X → (∀ μ ν, F.K μ ν x = 0) ∧ F.ψ x = 0 ∧ ∀ μ, F.p μ x = 0) :
    (∀ μ ν, (F.restrictSites X).K μ ν x = 0) ∧ (F.restrictSites X).ψ x = 0 ∧
      ∀ μ, (F.restrictSites X).p μ x = 0 := by
  by_cases hx : x ∈ X
  · simpa [hx] using h hx
  · simp [restrictSites, hx]

/-- The forms continued by `0` off `X` have the same second entry at the interior bonds of `X`. -/
theorem secondEntry_restrictSites [NeZero m] {a : ℂ} {U : Config N m} {b : Fin 4 × Site m}
    (hb : b ∈ innerBondsIn X) :
    (F.restrictSites X).secondEntry a U b.1 b.2 = F.secondEntry a U b.1 b.2 := by
  obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
  simp only [secondEntry, Pi.add_apply, restrictSites_p_of_mem h₀, D0, Dfw,
    restrictSites_ψ_of_mem h₀, restrictSites_ψ_of_mem h₁]
  rw [Ds2_congr_K a U (fun x μ ν hp ↦
    restrictSites_K_of_mem (plaqCorners_subset_iff.1 hp).1 μ ν) hb]

/-- The forms continued by `0` off `X` are forms of the same second entry on `X`. -/
theorem IsFormOf.restrictSites [NeZero m] {G : GaugeGroup N} {a : ℂ} {U : Config N m}
    {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ} (h : F.IsFormOf G a U X J) :
    (F.restrictSites X).IsFormOf G a U X J := by
  have hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → (F.restrictSites X).K μ ν x = F.K μ ν x :=
    fun x μ ν hp ↦ restrictSites_K_of_mem (plaqCorners_subset_iff.1 hp).1 μ ν
  have h' := h.congr_K hK
  refine ⟨h'.K_mem, h'.K_antisymm, fun x hx ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [restrictSites_ψ_of_mem hx]
    exact h.ψ_mem x hx
  · rw [restrictSites_p_of_mem (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1]
    exact h.p_mem b hb
  · exact (h.eq b hb).trans (secondEntry_restrictSites hb).symm

/-- The forms continued by `0` off `X` have the same numbers on `X`. -/
theorem IsOfUnitSizeOn.restrictSites {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {F : SecondEntryForms N S.size} {U : Config N S.size}
    {X : Finset (Site S.size)} {β γ : ℝ} (h : F.IsOfUnitSizeOn D U X β γ) :
    (F.restrictSites X).IsOfUnitSizeOn D U X β γ := fun x hx ↦ by
  have h' := (h x hx).congr_K (K' := (F.restrictSites X).K) fun x μ ν hp ↦
    restrictSites_K_of_mem (plaqCorners_subset_iff.1 hp).1 μ ν
  refine ⟨h'.K_le, h'.K_holder, fun y hy hyX ↦ ?_, (h x hx).ψ_holder.congr_fun fun _ y hy ↦ ?_,
    fun b hb hbx ↦ ?_⟩
  · rw [restrictSites_ψ_of_mem hyX]
    exact (h x hx).ψ_le y hy hyX
  · exact restrictSites_ψ_of_mem (by simpa [siteCell, LatticePaths.ofs_zero] using hy)
  · rw [restrictSites_p_of_mem (mem_singleton.1 hbx ▸ hx)]
    exact (h x hx).p_le b hb hbx

end SecondEntryForms

/-! ### The sites of `Z(σ)` -/

variable [NeZero N] {G : GaugeGroup N}

/-- **A site is in `Z(σ)` if the sites within `11M_wa_n` of it are in `Y(σ)`** (Core
`lem:cut-source-size`), for a sequence without a domain `Ω_{n+1}`: a cube of the walks which
contains the site has the side `M_wa_j`, `j ≤ n`, and its ninth enlargement lies within `11M_wa_j`
of the site. -/
theorem ParameterFamilies.ef_mem_ZSigma_of_forall_dinf_le {hG : G.LieInput} {T : SeqDom} {m n : ℕ}
    {κ : ℝ} (E : ParameterFamilies T hG m n κ) (hΩ : T.Ω (n + 1) = ∅)
    {Yc σ : Set (Tor (ellT T.L T.mT))} {x : Site (SequenceAverages.N0 T)}
    (hx : ∀ z, dinf z x ≤ 11 * (T.L ^ T.mM * T.L ^ n) → z ∈ YSigma (S := T) m n Yc σ) :
    T.ef x ∈ ZSigma E.hD m n Yc σ := by
  obtain ⟨q, hq, hxq⟩ := exists_inD_enl0 E.hD x (Set.mem_univ _)
  refine ⟨q, hq, fun z hz ↦ hx z ?_, x, WalkFamilies.enl_mono q (by norm_num) hxq, rfl⟩
  have hs : sM T q.1 ≤ sM T n := by
    have : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
    unfold sM sp eta
    gcongr
    exact scale_le_of_inD hΩ hq
  have h₁ : dist (T.ef z) (cubeC E.hM E.hR (q := q)) ≤ ((9 : ℕ) + 1 : ℝ) * sM T q.1 := hz
  have h₂ : dist (T.ef x) (cubeC E.hM E.hR (q := q)) ≤ ((0 : ℕ) + 1 : ℝ) * sM T q.1 := hxq
  have h₃ := dist_triangle_right (T.ef z) (T.ef x) (cubeC E.hM E.hR (q := q))
  rw [dist_eq_norm (T.ef z) (T.ef x), norm_emb_sub T.Lpos (SequenceAverages.N0_eq T)] at h₃
  have he := eta_pos (k := T.k) T.Lpos
  have h₄ : (dinf z x : ℝ) * eta T.L T.k ≤ 11 * (T.L ^ T.mM * T.L ^ n) * eta T.L T.k := by
    push_cast at h₁ h₂
    calc _ ≤ 11 * sM T n := by linarith
      _ = _ := by
        unfold sM sp
        push_cast
        ring
  exact_mod_cast le_of_mul_le_mul_right h₄ he

/-- **The source term of a source with bounded forms, read on the cubes of the field** (Core
`lem:cut-source-size`, "The bound"): `DomainSeq.decaysFrom_cubeForce` for forms which vanish outside
`𝒩` on the cubes of the field, if the part of `𝒩` in these cubes lies in `Z(σ)`. -/
theorem DomainSeq.decaysFrom_cubeForce_of_forall_mem {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
    {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
    {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx}
    {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size} (hE : E.ReadsCurrent)
    (hL : 12 ≤ C.L) (h : D.IsCubeFieldDefined E A₀ s F B) {H : SecondEntryForms N C.size} {γ' : ℝ}
    (hγ' : 0 ≤ γ') {𝒩 : Finset (Site C.size)}
    (h𝒩 : ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), x ∈ 𝒩 →
      x ∈ cubeCore E A₀ s)
    (hH : ∀ b ∈ innerBondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)),
      AdF1 F.gauge⁻¹ 𝔧 b.1 b.2 = H.secondEntry (C.spacing 0 : ℂ) F.config b.1 b.2)
    (hs : H.IsOfUnitSizeOn D F.config ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) E.β γ')
    (h₀ : ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), x ∉ 𝒩 →
      (∀ μ ν, H.K μ ν x = 0) ∧ H.ψ x = 0 ∧ ∀ μ, H.p μ x = 0) :
    D.DecaysFrom 𝒩 (F.config.cast D.size_eq_N0) E.β (E.θ / 2)
      (E.sourceConst * Real.exp (16 * κ) * γ') (D.cubeForce E A₀ s F 𝔧) := by
  classical
  set X := (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)
  exact (decaysFrom_cubeForce hE hL h hγ' (𝒩 := 𝒩.filter (· ∈ X))
    (fun x hx ↦ h𝒩 x (mem_filter.1 hx).2 (mem_filter.1 hx).1)
    (fun b hb ↦ (hH b hb).trans (SecondEntryForms.secondEntry_restrictSites hb).symm)
    hs.restrictSites
    fun x hx ↦ SecondEntryForms.restrictSites_eq_zero fun hxX ↦
      h₀ x hxX fun hx' ↦ hx (mem_filter.2 ⟨hx', hxX⟩)).mono (filter_subset _ _)

/-! ### The support of the source -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- **Five layers of cubes of `𝗋_n` at least separate `W_h^{∼3}` from the complement of `X^{∼-2}`**
(Core `lem:reduced-regions`): `W_h^{∼3}` lies in `W_{n-1}^{∼3}`, and `W_{n-1}^{∼8}` in `X^{∼-2}`. -/
theorem IsSmallOld.distGE_oldNbhd_three_compl (hX : ℓ.IsSmallOld P X) :
    DistGE (5 * (C.M * C.R n * C.L ^ n)) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.componentInterior X 2)ᶜ := by
  have hh := hX.oldOrder_lt
  have hn : n - 1 + 1 = n := by omega
  have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by omega) 3 5
  rw [hn] at h₁
  refine h₁.mono le_rfl ?_ (compl_subset_compl.2
    (hX.oldNbhd_subset_componentInterior_two (by omega) (by omega) (by norm_num)))
  rcases (show P.oldOrder n ≤ n - 1 by omega).eq_or_lt with h | h
  · rw [← h]
  · exact (hX.oldNbhd_subset_oldNbhd le_rfl h (by omega) (by norm_num)).trans
      (oldNbhd_mono (by norm_num))

namespace AreSmallOld

/-- **`W_h^{∼3}` lies in `Z(σ₁)`** (Core `lem:cut-source-size`), for a component `X` in the domain
`Y` of the third field and every choice of its parameters, if `3M_w ≤ M`: the sites within
`11M_wa_n` lie in `X^{∼-2}`, hence in the centre of the field. -/
theorem oldNbhd_three_subset_cubeCore (h𝒳 : ℓ.AreSmallOld P 𝒳) {eW : ℕ} (hw : eW ≤ C.eM)
    (hwM : 3 * C.L ^ eW ≤ C.M) {hG : G.LieInput} {κ : ℝ}
    (E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ) (hX : X ∈ 𝒳)
    (hXY : X ⊆ Y) (s : (C.pi n ℓ.ord_le).Idx → ℂ) :
    ℓ.oldNbhd X (P.oldOrder n) 3 ⊆
      DomainSeq.cubeCore (hn := ℓ.ord_le) E (ℓ.labelFieldCentre 𝒳 Y) s := fun x hx ↦ by
  set D := ℓ.toDomainSeq.reblock eW hw
  refine DomainSeq.mem_cubeCore.2 (E.ef_mem_ZSigma_of_forall_dinf_le ?_ fun z hz ↦ ?_)
  · change C.toScales.toTorus (ℓ.Ω (n + 1)) = ∅
    rw [ℓ.Ω_of_lt (n + 1) n.lt_succ_self, Scales.toTorus_empty]
  obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 z
  rw [Blocks.dinf_cast] at hz
  have hzX : z ∈ ℓ.componentInterior X 2 := by
    by_contra hz'
    have h₁ := (h𝒳 X hX).distGE_oldNbhd_three_compl x hx z (mem_compl.2 hz')
    rw [Blocks.dinf_comm] at h₁
    have h₂ : 11 * (C.L ^ eW * C.L ^ n) < 5 * (C.M * C.R n * C.L ^ n) := by
      have hR : 0 < C.R n := pow_pos C.L_pos _
      have hL : 0 < C.L ^ n := pow_pos C.L_pos _
      have hW : 0 < C.L ^ eW := pow_pos C.L_pos _
      calc 11 * (C.L ^ eW * C.L ^ n) < 5 * (3 * C.L ^ eW * C.L ^ n) := by nlinarith
        _ ≤ 5 * (C.M * C.L ^ n) := by gcongr
        _ ≤ _ := by
          gcongr
          exact Nat.le_mul_of_pos_right _ hR
    have h₃ : dinf z x ≤ 11 * (C.L ^ eW * C.L ^ n) := hz
    omega
  rw [DomainSeq.ySigma_torusRegion (hn := ℓ.ord_le)]
  change (z.cast D.size_eq_N0).cast D.size_eq_N0.symm ∈ (C.pi n ℓ.ord_le).unionSites _
  rw [Site.cast_cast, Site.cast_rfl]
  refine CubeGrid.mem_unionSites.2 (mem_union_left _ (mem_inter.2 ⟨hXY (CubeGrid.mem_unionSites.1
    (componentInterior_subset X hzX)), mem_biUnion.2 ⟨X, hX, ?_⟩⟩))
  exact CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2
    ⟨z, mem_siteNbhd.2 ⟨z, hzX, by simp⟩, rfl⟩

/-- **`N_𝒲` lies in `Z(σ₁)` on the cubes of the field** (Core `lem:cut-source-size`), if its domain
`Y` contains every component of `𝒳` which it meets, as the domains of a body do
(`Label.AreSmallOld.subset_bodyCubes`). -/
theorem mem_cubeCore_of_mem_cutSourceNbhd (h𝒳 : ℓ.AreSmallOld P 𝒳) {eW : ℕ} (hw : eW ≤ C.eM)
    (hwM : 3 * C.L ^ eW ≤ C.M) {hG : G.LieInput} {κ : ℝ}
    (E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (s : (C.pi n ℓ.ord_le).Idx → ℂ) {x : Site C.size}
    (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y) (hx : x ∈ ℓ.cutSourceNbhd P 𝒳) :
    x ∈ DomainSeq.cubeCore (hn := ℓ.ord_le) E (ℓ.labelFieldCentre 𝒳 Y) s := by
  obtain ⟨X, hX, hxX⟩ := h𝒳.exists_mem_of_mem_cutSourceNbhd
    (Λ := fun X ↦ ℓ.oldNbhd X (P.oldOrder n) 3) (fun _ _ ↦ Subset.rfl) hx
  have hxX' := componentInterior_subset X
    (h𝒳.oldNbhd_three_subset_componentInterior hX le_rfl hxX)
  exact h𝒳.oldNbhd_three_subset_cubeCore hw hwM E hX (hY X hX ⟨_, mem_inter.2
    ⟨CubeGrid.mem_unionSites.1 hxX', CubeGrid.mem_unionSites.1 hxY⟩⟩) s hxX

variable {F : PairFrame N C.size} {B : Finset (C.pi n ℓ.ord_le).Idx} {𝔧 : Form1 N C.size}

/-- **The bound of the source of the third field** (Core `lem:cut-source-size`, "The bound"): if the
source `𝔧`, in the frame, has forms over the configuration of the frame on the cubes of the field,
whose five numbers in the units of the sequence of the label are at most `γ'` and which vanish
outside `N_𝒲` there, then `‖𝔣'‖_{y,β} ≤ Ce^{16κ₁}γ'e^{-δ₅d(y, N_𝒲)}`, the form of
`eq:cut-source-supposition`.  The constant is `ParameterFamilies.sourceConst`. -/
theorem decaysFrom_cubeForce_cutSourceNbhd (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eW : ℕ}
    (hw : eW ≤ C.eM) (hwM : 3 * C.L ^ eW ≤ C.M) {hG : G.LieInput} {κ : ℝ}
    {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ} (hE : E.ReadsCurrent)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {s : (C.pi n ℓ.ord_le).Idx → ℂ} (hB : B ⊆ Y)
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined (hn := ℓ.ord_le) E
      (ℓ.labelFieldCentre 𝒳 Y) s F B) {H : SecondEntryForms N C.size} {γ' : ℝ} (hγ' : 0 ≤ γ')
    (hH : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites
        (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s)),
      AdF1 F.gauge⁻¹ 𝔧 b.1 b.2 = H.secondEntry (C.spacing 0 : ℂ) F.config b.1 b.2)
    (hs : H.IsOfUnitSizeOn (ℓ.toDomainSeq.reblock eW hw) F.config
      ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s)) E.β γ')
    (h₀ : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s),
      x ∉ ℓ.cutSourceNbhd P 𝒳 → (∀ μ ν, H.K μ ν x = 0) ∧ H.ψ x = 0 ∧ ∀ μ, H.p μ x = 0) :
    (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳)
      (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2)
      (E.sourceConst * Real.exp (16 * κ) * γ')
      ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y) s F 𝔧) :=
  DomainSeq.decaysFrom_cubeForce_of_forall_mem hE (by omega) h hγ'
    (fun _ hx ↦ h𝒳.mem_cubeCore_of_mem_cutSourceNbhd hw hwM E hY s
      (CubeGrid.unionSites_mono (h.parameters.fieldCubes_subset.trans
        (union_subset inter_subset_left hB)) hx)) hH hs h₀

end AreSmallOld

/-- **The sites within `11M_ca_h` of `𝒲₂` lie in `N_𝒲`** (Core `lem:cut-source-size`: "since
`11M_ca_h ≤ ½σ`"), for `M_c ≤ M` and `L ≥ 28`. -/
theorem siteNbhd_chainNbhd_two_subset_cutSourceNbhd (hL : 28 ≤ C.L) {eMc : ℕ} (hc : eMc ≤ C.eM) :
    siteNbhd (ℓ.chainNbhd P 𝒳 2) (11 * (C.L ^ eMc * C.L ^ P.oldOrder n)) ⊆
      ℓ.cutSourceNbhd P 𝒳 := by
  refine siteNbhd_mono Subset.rfl ((Nat.le_div_iff_mul_le two_pos).2 ?_)
  have hR : 0 < C.R (P.oldOrder n + 1) := pow_pos C.L_pos _
  have hM : C.L ^ eMc ≤ C.M := Nat.pow_le_pow_right C.L_pos hc
  calc 11 * (C.L ^ eMc * C.L ^ P.oldOrder n) * 2 = C.L ^ eMc * (22 * C.L ^ P.oldOrder n) := by ring
    _ ≤ C.M * (C.L * C.L ^ P.oldOrder n) := by
      gcongr
      omega
    _ = C.M * C.L ^ (P.oldOrder n + 1) := by ring
    _ ≤ _ := by
      gcongr
      exact Nat.le_mul_of_pos_right _ hR

end Label

end CoreLean.WilsonLoop
