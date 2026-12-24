module

public import CoreLean.RetainedSupportRestriction
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.Lattice.ConfigCastSupport

@[expose] public section

/-!
# Fields on a support as upstream's supported configurations

`def:support` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) has two
formalisations in `CoreLean`.  Ours (`Core/RegularFields.lean`) has the bonds `bondsIn W` of a
`Finset` `W` of fine sites, the fields `SupportField G W` with values in `G`, the restriction and
the extension by any background, the action `A_W` (`SupportField.action`), the regular fields
`regularFields D W hG α` (`𝔘_W(α)`) and the gauge action.  Upstream's
(`CoreLean/RetainedSupportRestriction.lean`) has the bonds `supportBondSet S W` of a set `W` of
sites of its fine lattice, the configurations `SupportedConfig S W N` with values in
`GL(N, ℂ)`, `restrictSupport`, the extension by `1` (`supportedConfigValue`), `supportAction` and
`SupportedRegularField`, on which its `lem:support` and `lem:critical` on a support are stated.
This file identifies the two.

## Main definitions

* `CoreLean.WilsonLoop.bondsInEquiv`: the bonds of `W` are upstream's bonds of the transported
  support `Site.cast h '' W`.
* `CoreLean.WilsonLoop.SupportField.toSupported`: a field on `W` as upstream's supported
  configuration.
* `CoreLean.WilsonLoop.SupportField.equivSupported`: the fields on `W` are the supported
  configurations with values in `G`.

## Main statements

* `CoreLean.WilsonLoop.plaqBoundHS_toConfig_iff_forall_plaqCorners_subset`: upstream's
  `PlaqBoundHS V D c` on a `Finset` `D` is the bound on the plaquettes with corners in `D`;
  `CoreLean.WilsonLoop.DomainSeq.hasSmallPlaquettes_iff_plaqBoundHS`: so the plaquette bound of
  `𝔘(α)` at the order `n` (`DomainSeq.HasSmallPlaquettes`) is `PlaqBoundHS` on `Ω_n`.
* `CoreLean.WilsonLoop.SupportField.toSupported_injective`,
  `CoreLean.WilsonLoop.SupportField.range_toSupported`: `toSupported` is injective, and its range
  is the set of the supported configurations with values in `G`.
* `CoreLean.WilsonLoop.SupportField.toSupported_restrict`,
  `CoreLean.WilsonLoop.SupportField.supportedConfigValue_toSupported`: our restriction is
  `restrictSupport`, and our extension by `1` is `supportedConfigValue`.
* `CoreLean.WilsonLoop.SupportField.supportAction_toSupported`: our `A_W` is `supportAction`.
* `CoreLean.WilsonLoop.SupportField.toSupported_smul`: the gauge action on the fields on `W` is
  upstream's gauge covariance of supported configurations (the restriction of the gauge transform
  of the extension, as in `CoreLean.RetainedVariational.supportAction_gauge`).
* `CoreLean.WilsonLoop.supportedRegularField_toSupported_iff`: for `α ≥ 0`, a field lies in
  `𝔘_W(α)` (`regularFields D W hG α`) if and only if it is upstream's `SupportedRegularField` for
  the sequence `D.toSeqDom`; `CoreLean.WilsonLoop.mem_regularFields_of_supportedRegularField` is
  the direction which holds for every `α`, and
  `CoreLean.WilsonLoop.image_toSupported_regularFields` the equality of sets.

## Implementation notes

* **The support.**  Upstream's support `W : Set (Site N₀)` is a set of sites of its fine lattice
  with `N₀ = nn (hS S) m_𝕋 k 0` sites per side, not a subset of the torus.  So our support `W`
  goes to its transport `Site.cast h '' W` along `h : S.size = N₀`
  (`CoreLean.WilsonLoop.DomainSeq.size_eq_N0`), not to the subset `S.emb '' W` or
  `S.toTorus W` of the torus.  The points of the torus of the transported support are those of
  `W` (`CoreLean.WilsonLoop.DomainSeq.ef_image_cast`): this is the set `S.ef '' W` read by
  upstream's `SupportedDataFibre`.
* **Generality.**  Everything except the regular fields holds for any `S' : SeqDom` and any
  `h : n = N₀(S')`: the bonds, the restriction, the extension and the action of upstream depend
  on `S'` only through the size of its fine lattice.
* **The regular fields.**  `RetainedBaseFieldBounds` bounds `|U(∂p_{μν}(x)) - 1|` for all
  `μ, ν` with corners in `W ∩ Ω_j`, while our `regularFields` bounds the positive plaquettes
  `μ < ν` of `W ∩ Ω_j`.  They agree because `|U(∂p_{νμ}) - 1| = |U(∂p_{μν}) - 1|` for unitary
  plaquettes (`CoreLean.WilsonLoop.plaqDev_swap`) and `U(∂p_{μμ}) = 1`; the latter needs the bound
  to be nonnegative, whence `0 ≤ α` in the equivalence (the Core's `α` are positive).  Without it
  the sets differ: for `α < 0` and `W` the three sites `x, x + e_μ, x + 2e_μ` of a line (they
  lie in `W ∩ Ω_0`, as `Ω_0 = 𝕋`), `𝔘_W(α)` is everything and upstream's set is empty.  The
  current conditions agree: `Six (PlaqIn W) μ x` is our `innerBondsIn W`
  (`CoreLean.WilsonLoop.six_plaqIn_coe_iff`), and upstream's spacings `a0`, `sp L k j` are
  `Scales.spacing` (`CoreLean.WilsonLoop.Scales.sp_eq_spacing`, `Core/SeqDomBridge.lean`).
* **Where things live.**  The transports of upstream's predicates along an equality of sizes are
  in `Lattice/ConfigCastSupport.lean`; `plaqDev_swap` is in `Proof/PlaquetteTest.lean`; the
  spacings and the transported supports of `D.toSeqDom` are in `Core/SeqDomBridge.lean`.

## References

* Core, `def:support`(i), (iii), `def:regular-fields`(i), `lem:action`(ii).
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n n' : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Lattices LatticePaths SupportCont SequenceOperators BlockHolonomies RetainedVariational

/-! ### Plaquettes and bonds of a `Finset` in upstream's predicates -/

section Finset

variable [NeZero n] {D : Finset (Site n)}

omit [NeZero n] in
/-- The corners of the plaquette `p_{μν}(x)` lie in the set of the sites of `D` (upstream's
`PlaqIn`) if and only if they lie in `D`. -/
theorem plaqIn_coe_iff {μ ν : Fin 4} {x : Site n} :
    PlaqIn (D : Set (Site n)) μ ν x ↔ plaqCorners x μ ν ⊆ D := by
  rw [plaqCorners_subset_iff]
  rfl

/-- The six plaquettes of a bond lie in `D` (upstream's `Six (PlaqIn D)`) if and only if the bond
is an inner bond of `D`. -/
theorem six_plaqIn_coe_iff {μ : Fin 4} {x : Site n} :
    Six (PlaqIn (D : Set (Site n))) μ x ↔ (μ, x) ∈ innerBondsIn D := by
  simp only [Six, plaqIn_coe_iff, mem_innerBondsIn]

/-- The bond `(μ, x)` lies in upstream's `bondsOf D μ` if and only if it is a bond of `D`. -/
theorem mem_bondsOf_coe_iff {μ : Fin 4} {x : Site n} :
    x ∈ bondsOf (D : Set (Site n)) μ ↔ (μ, x) ∈ bondsIn D := by
  rw [mem_bondsIn]
  rfl

variable {G : GaugeGroup N}

/-- The plaquettes of a gauge field with corners in `D` satisfy upstream's bound
`PlaqBoundHS V D c` if and only if the positive plaquettes of `D` do, for `c ≥ 0`. -/
theorem plaqBoundHS_toConfig_iff {V : GField G n} {c : ℝ} (hc : 0 ≤ c) :
    PlaqBoundHS V.toConfig (D : Set (Site n)) c ↔ ∀ p ∈ plaquettesIn D, (plaqDev V p : ℝ) ≤ c :=
  ⟨fun hV _ hp ↦ hV _ _ _ (plaqIn_coe_iff.2 (mem_plaquettesIn.1 hp).2),
    fun hV _ _ _ hx ↦ plaqDev_le_of_forall_mem_plaquettesIn hc hV (plaqIn_coe_iff.1 hx)⟩

omit [NeZero n] in
/-- The plaquettes of a gauge field with corners in `D` satisfy upstream's bound
`PlaqBoundHS V D c` if and only if `|V(∂p_{μν}(x)) - 1| ≤ c` for every plaquette of either
orientation whose corners lie in `D`. -/
theorem plaqBoundHS_toConfig_iff_forall_plaqCorners_subset {V : GField G n} {c : ℝ} :
    PlaqBoundHS V.toConfig (D : Set (Site n)) c ↔
      ∀ x μ ν, plaqCorners x μ ν ⊆ D → (plaqDev V (x, μ, ν) : ℝ) ≤ c :=
  ⟨fun hV x μ ν hx ↦ hV μ ν x (plaqIn_coe_iff.2 hx), fun hV μ ν x hx ↦
    hV x μ ν (plaqIn_coe_iff.1 hx)⟩

end Finset

/-- **The plaquette bound of `𝔘(α)` at the order `n` is upstream's `PlaqBoundHS`** on `Ω_n`
with the bound `α (a₀/a_n)²` (`plaqBoundHS_toConfig_iff_forall_plaqCorners_subset`). -/
theorem DomainSeq.hasSmallPlaquettes_iff_plaqBoundHS {G : GaugeGroup N} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {n : ℕ} {U : GField G S.size} {α : ℝ} :
    D.HasSmallPlaquettes n U α ↔
      PlaqBoundHS U.toConfig (D.Ω n : Set (Site S.size)) (α * (S.spacing 0 / S.spacing n) ^ 2) :=
  plaqBoundHS_toConfig_iff_forall_plaqCorners_subset.symm

/-! ### The bonds of a support -/

section Bonds

variable [NeZero n] (S' : SeqDom) (h : n = SequenceAverages.N0 S') (D : Finset (Site n))

/-- The transported bond `(μ, x)` is a bond of upstream's transported support if and only if it is
a bond of `D`. -/
@[simp]
theorem cast_mem_supportBondSet {μ : Fin 4} {x : Site n} :
    (μ, x.cast h) ∈ supportBondSet S' (Site.cast h '' (D : Set (Site n))) ↔ (μ, x) ∈ bondsIn D :=
  (cast_mem_bondsOf_image_cast h).trans mem_bondsOf_coe_iff

/-- A bond of upstream's fine lattice is a bond of the transported support if and only if the
bond transported back is a bond of `D`. -/
theorem mem_supportBondSet_iff {b : Fin 4 × Site (SequenceAverages.N0 S')} :
    b ∈ supportBondSet S' (Site.cast h '' (D : Set (Site n))) ↔
      (b.1, b.2.cast h.symm) ∈ bondsIn D := by
  rw [← cast_mem_supportBondSet S' h, Site.cast_cast_symm]

variable {h D} in
/-- **Configurations which agree on the bonds of `D` agree, transported, on upstream's bonds of
the transported support.** -/
theorem EqOnBondsIn.cast {U U' : Config N n} (hU : EqOnBondsIn D U U') {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S')} (hx : x ∈ bondsOf (Site.cast h '' (D : Set (Site n))) μ) :
    U.cast h μ x = U'.cast h μ x := by
  have hb := (mem_supportBondSet_iff S' h D (b := (μ, x))).1 hx
  rw [← Site.cast_cast_symm h x, Config.cast_apply_cast, Config.cast_apply_cast]
  exact hU _ hb

/-- **The bonds of `D` are upstream's bonds of the transported support** (Core, `def:support`):
`(μ, x) ↦ (μ, x)` along `h : n = N₀`. -/
def bondsInEquiv : bondsIn D ≃ supportBondSet S' (Site.cast h '' (D : Set (Site n))) where
  toFun b := ⟨(b.1.1, b.1.2.cast h), (cast_mem_supportBondSet S' h D).2 b.2⟩
  invFun b := ⟨(b.1.1, b.1.2.cast h.symm), (mem_supportBondSet_iff S' h D).1 b.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Site.cast_symm_cast h _))
  right_inv _ := Subtype.ext (Prod.ext rfl (Site.cast_cast_symm h _))

@[simp]
theorem coe_bondsInEquiv_apply (b : bondsIn D) :
    (bondsInEquiv S' h D b : Fin 4 × Site (SequenceAverages.N0 S')) = (b.1.1, b.1.2.cast h) :=
  rfl

@[simp]
theorem coe_bondsInEquiv_symm_apply (b : supportBondSet S' (Site.cast h '' (D : Set (Site n)))) :
    ((bondsInEquiv S' h D).symm b : Fin 4 × Site n) = (b.1.1, b.1.2.cast h.symm) :=
  rfl

end Bonds

/-! ### Fields on a support as supported configurations -/

namespace SupportField

variable [NeZero n] {G : GaugeGroup N} {D : Finset (Site n)} (S' : SeqDom)
  (h : n = SequenceAverages.N0 S')

/-- **A field on `D` as upstream's supported configuration** on the transported support: the
value at a bond is the value of the field at the bond, read in `GL(N, ℂ)` (Core,
`def:support`). -/
def toSupported (U : SupportField G D) : SupportedConfig S' (Site.cast h '' (D : Set (Site n))) N :=
  fun b ↦ (U ((bondsInEquiv S' h D).symm b) : GLN)

/-- The value of the supported configuration at a bond is the value of the field at the bond
transported back. -/
theorem toSupported_apply (U : SupportField G D)
    (b : supportBondSet S' (Site.cast h '' (D : Set (Site n)))) :
    U.toSupported S' h b = (U ((bondsInEquiv S' h D).symm b) : GLN) :=
  rfl

@[simp]
theorem toSupported_bondsInEquiv (U : SupportField G D) (b : bondsIn D) :
    U.toSupported S' h (bondsInEquiv S' h D b) = (U b : GLN) := by
  rw [toSupported_apply, Equiv.symm_apply_apply]

/-- The supported configuration of a field on `D` takes values in `G`. -/
theorem toSupported_mem (U : SupportField G D)
    (b : supportBondSet S' (Site.cast h '' (D : Set (Site n)))) :
    U.toSupported S' h b ∈ G.carrier :=
  (U _).2

/-- **The supported configurations of the fields on `D` are those with values in `G`** (the first
condition of upstream's `SupportedRegularField`). -/
theorem range_toSupported :
    range (toSupported (G := G) (D := D) S' h) = {V | ∀ b, V b ∈ G.carrier} := by
  refine Set.ext fun V ↦ ⟨?_, fun hV ↦ ?_⟩
  · rintro ⟨U, rfl⟩
    exact toSupported_mem S' h U
  · refine ⟨fun b ↦ ⟨V (bondsInEquiv S' h D b), hV _⟩, funext fun b ↦ ?_⟩
    rw [toSupported_apply, Equiv.apply_symm_apply]

/-- **The fields on `D` are the supported configurations with values in `G`**:
`SupportField.toSupported` as an equivalence. -/
def equivSupported :
    SupportField G D ≃
      {V : SupportedConfig S' (Site.cast h '' (D : Set (Site n))) N // ∀ b, V b ∈ G.carrier} where
  toFun U := ⟨U.toSupported S' h, toSupported_mem S' h U⟩
  invFun V b := ⟨V.1 (bondsInEquiv S' h D b), V.2 _⟩
  left_inv U := funext fun b ↦ Subtype.ext (toSupported_bondsInEquiv S' h U b)
  right_inv V := Subtype.ext <| funext fun b ↦
    congrArg V.1 ((bondsInEquiv S' h D).apply_symm_apply b)

@[simp]
theorem coe_equivSupported_apply (U : SupportField G D) :
    (equivSupported S' h U : SupportedConfig S' (Site.cast h '' (D : Set (Site n))) N) =
      U.toSupported S' h :=
  rfl

/-- A field on `D` is determined by its supported configuration. -/
theorem toSupported_injective : Function.Injective (toSupported (G := G) (D := D) S' h) :=
  fun _ _ hUV ↦ (equivSupported S' h).injective (Subtype.ext hUV)

/-- The supported configuration depends continuously on the field. -/
theorem continuous_toSupported : Continuous (toSupported (G := G) (D := D) S' h) :=
  continuous_pi fun _ ↦ continuous_subtype_val.comp (continuous_apply _)

/-! #### Restriction and extension -/

/-- **Our restriction is upstream's `restrictSupport`**, along `h`. -/
theorem toSupported_restrict (V : GField G n) :
    (restrict D V).toSupported S' h =
      restrictSupport S' (Site.cast h '' (D : Set (Site n))) (V.toConfig.cast h) := by
  funext b
  rw [toSupported_apply, restrictSupport, ← Site.cast_cast_symm h b.1.2, Config.cast_apply_cast]
  rfl

/-- **Our extension by `1` is upstream's `supportedConfigValue`**, along `h`. -/
theorem supportedConfigValue_toSupported (U : SupportField G D) :
    supportedConfigValue S' (Site.cast h '' (D : Set (Site n))) (U.toSupported S' h) =
      (U.extend 1).toConfig.cast h := by
  funext μ y
  rw [← Site.cast_cast_symm h y, Config.cast_apply_cast]
  set x := y.cast h.symm
  by_cases hb : (μ, x) ∈ bondsIn D
  · rw [supportedConfigValue, dite_eq_left ((cast_mem_supportBondSet S' h D).2 hb),
      GField.toConfig_apply, extend_of_mem 1 U hb]
    exact toSupported_bondsInEquiv S' h U ⟨(μ, x), hb⟩
  · rw [supportedConfigValue, dite_eq_right (mt (cast_mem_supportBondSet S' h D).1 hb),
      GField.toConfig_apply, extend_of_notMem 1 U hb]
    rfl

/-! #### The action -/

-- Classical decidability of `PlaqIn`, as in upstream's `supportAction`.
open scoped Classical in
/-- The action `A_D` as upstream's sum over all sites and directions. -/
theorem action_eq_sum (U : SupportField G D) :
    U.action = ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν ∧ PlaqIn (D : Set (Site n)) μ ν x then
        (actionTerm (U.extend 1).toConfig μ ν x).re else 0 := by
  rw [action, plaquettesIn, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [plaqIn_coe_iff]

-- Classical decidability of `PlaqIn`, as in upstream's `supportAction`.
open scoped Classical in
/-- **Our action `A_D` is upstream's `supportAction`** (Core, `def:support`(iii)). -/
theorem supportAction_toSupported (U : SupportField G D) :
    supportAction S' (Site.cast h '' (D : Set (Site n))) (U.toSupported S' h) = U.action := by
  rw [supportAction, supportedConfigValue_toSupported, Site.sum_cast h, action_eq_sum]
  simp only [plaqIn_image_cast, actionTerm_cast]

/-! #### The gauge action -/

/-- **The gauge action is upstream's gauge covariance of supported configurations**: the
supported configuration of `u • U` is the restriction of the gauge transform, by `u`
transported along `h`, of the configuration read by `supportedConfigValue`.  This is the form in
which upstream transforms supported configurations
(`CoreLean.RetainedVariational.supportAction_gauge`). -/
theorem toSupported_smul (u : GaugeTransform G.carrier n) (U : SupportField G D) :
    (u • U).toSupported S' h =
      restrictSupport S' (Site.cast h '' (D : Set (Site n)))
        ((supportedConfigValue S' (Site.cast h '' (D : Set (Site n))) (U.toSupported S' h)).gauge
          fun y ↦ (u (y.cast h.symm) : GLN)) := by
  have hu : u • U = restrict D (u • U.extend 1) := by rw [restrict_smul, restrict_extend]
  rw [hu, toSupported_restrict, GField.toConfig_smul_eq_gauge, Config.cast_gauge,
    supportedConfigValue_toSupported]

end SupportField

/-! ### The regular fields -/

section Regular

variable {G : GaugeGroup N}

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {W : Finset (Site S.size)}

variable (hG : G.LieInput) (α : ℝ) (U : SupportField G W)

/-- The plaquette conditions of upstream's `RetainedBaseFieldBounds` at the scale `j`, for the
configuration of a field on `W`, are the plaquette conditions of `𝔘_W(α)`, for `α ≥ 0`. -/
theorem plaqBoundHS_toSupported_iff (hα : 0 ≤ α) (j : ℕ) :
    PlaqBoundHS ((U.extend 1).toConfig.cast D.size_eq_N0)
        (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ∩ D.toSeqDom.toDomSeq.Ω j)
        (α * (SequenceAverages.a0 D.toSeqDom / Lattices.sp D.toSeqDom.L D.toSeqDom.k j) ^ 2) ↔
      ∀ p ∈ plaquettesIn (W ∩ D.Ω j),
        (plaqDev (U.extend 1) p : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 := by
  rw [D.image_cast_inter_toDomSeq_Ω, plaqBoundHS_cast_iff, D.a0_toSeqDom, D.sp_toSeqDom]
  exact plaqBoundHS_toConfig_iff (V := U.extend 1) (mul_nonneg hα (sq_nonneg _))

/-- The current conditions of upstream's `RetainedBaseFieldBounds` at the scale `j`, for the
configuration of a field on `W`, are the current conditions of `𝔘_W(α)`. -/
theorem currentBound_toSupported_iff (j : ℕ) :
    (∀ μ x, x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ∩ D.toSeqDom.toDomSeq.Ω j →
      x + unit (SequenceAverages.N0 D.toSeqDom) μ ∈
        Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ∩ D.toSeqDom.toDomSeq.Ω j →
      Six (PlaqIn (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))) μ x →
      ‖current (SequenceAverages.a0 D.toSeqDom : ℂ) hG
        ((U.extend 1).toConfig.cast D.size_eq_N0) μ x‖ ≤
        α / Lattices.sp D.toSeqDom.L D.toSeqDom.k j ^ 3) ↔
      ∀ b ∈ innerBondsIn W, b ∈ bondsIn (D.Ω j) →
        ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig b.1 b.2‖ ≤ α / S.spacing j ^ 3 := by
  rw [D.image_cast_inter_toDomSeq_Ω, Prod.forall, D.a0_toSeqDom, D.sp_toSeqDom]
  refine forall_congr' fun μ ↦ ?_
  rw [Site.forall_cast D.size_eq_N0]
  refine forall_congr' fun x ↦ ?_
  rw [← Site.cast_unit D.size_eq_N0, ← Site.cast_add, Site.cast_mem_image_cast,
    Site.cast_mem_image_cast, six_plaqIn_image_cast, current_cast, six_plaqIn_coe_iff]
  refine ⟨fun H hin hb ↦ ?_, fun H hx hxμ hin ↦ H hin ?_⟩
  · obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 hb
    obtain ⟨hxW, hxμW⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn W hin)
    exact H (Finset.mem_inter.2 ⟨hxW, hx⟩) (Finset.mem_inter.2 ⟨hxμW, hxμ⟩) hin
  · exact mem_bondsIn.2 ⟨(Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 hxμ).2⟩

/-- **`𝔘_W(α)` is upstream's `SupportedRegularField`** (Core, `def:support`(i),
`def:regular-fields`(i)): for `α ≥ 0`, a field on `W` is regular for the sequence `D` if and only
if its supported configuration is regular in upstream's sense for `D.toSeqDom`.  For `α < 0` only
the direction `mem_regularFields_of_supportedRegularField` holds (see the implementation
notes). -/
theorem supportedRegularField_toSupported_iff (hα : 0 ≤ α) :
    SupportedRegularField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (U.toSupported D.toSeqDom D.size_eq_N0) α ↔ U ∈ regularFields D W hG α := by
  rw [SupportedRegularField, SupportField.supportedConfigValue_toSupported,
    WalkLocal.RetainedBaseFieldBounds, regularFields, Set.mem_ofPred_eq, ← forall₂_and]
  simp only [SupportField.toSupported_mem, implies_true, true_and]
  -- `D.toSeqDom.k` is `S.k` by definition (`DomainSeq.toSeqDom_k`)
  exact forall₂_congr fun j _ ↦
    and_congr (plaqBoundHS_toSupported_iff α U hα j) (currentBound_toSupported_iff hG α U j)

/-- **Upstream's regular supported fields are regular** (one direction of
`supportedRegularField_toSupported_iff`, for every `α`). -/
theorem mem_regularFields_of_supportedRegularField
    (hU : SupportedRegularField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0) α) : U ∈ regularFields D W hG α := by
  rw [SupportedRegularField, SupportField.supportedConfigValue_toSupported] at hU
  refine ⟨fun j hj p hp ↦ ?_, fun j hj ↦ (currentBound_toSupported_iff hG α U j).1 (hU.2 j hj).2⟩
  have hP := (hU.2 j hj).1
  rw [D.image_cast_inter_toDomSeq_Ω, plaqBoundHS_cast_iff] at hP
  have := hP _ _ _ (plaqIn_coe_iff.2 (mem_plaquettesIn.1 hp).2)
  rwa [D.a0_toSeqDom, D.sp_toSeqDom] at this

/-- **The image of `𝔘_W(α)` is upstream's set of regular supported fields**, for `α ≥ 0`:
`SupportField.toSupported` maps `regularFields D W hG α` onto the supported configurations
satisfying `SupportedRegularField` for `D.toSeqDom` (it is injective,
`SupportField.toSupported_injective`). -/
theorem image_toSupported_regularFields (hα : 0 ≤ α) :
    SupportField.toSupported D.toSeqDom D.size_eq_N0 '' regularFields D W hG α =
      {V | SupportedRegularField D.toSeqDom hG
        (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) V α} := by
  ext V
  refine ⟨?_, fun hV ↦ ?_⟩
  · rintro ⟨U, hU, rfl⟩
    exact (supportedRegularField_toSupported_iff hG α U hα).2 hU
  · obtain ⟨U, rfl⟩ : V ∈ range (SupportField.toSupported (G := G) D.toSeqDom D.size_eq_N0) :=
      (SupportField.range_toSupported (G := G) (D := W) D.toSeqDom D.size_eq_N0).symm ▸ hV.1
    exact ⟨U, (supportedRegularField_toSupported_iff hG α U hα).1 hV, rfl⟩

end Regular

end WilsonLoop

end CoreLean
