module

public import CoreLean.WilsonLoop.Core.RegularTermsLink
public import CoreLean.WilsonLoop.Core.TorusAgreement
public import CoreLean.WilsonLoop.Core.TorusCarried
public import CoreLean.WilsonLoop.Core.TorusFamilyRegular

@[expose] public section

/-!
# The Grid Map of a Small Shift

A small shift of a set of sites of one torus into a second torus is a map of the grids of the two reference sequences. It carries the pairs of the lattice of a density to
the pairs over the sequence, and the old regular terms of two densities whose families agree on the small domains have the same values along it.

## Main Definitions

* `LocalShift.restrict`: the shift of a smaller set.
* `LocalShift.toGridMap`: **the grid map of a shift**.
* `PairCorrOn`, `RealCorrOn`: the correspondence of pairs, and of gauge fields, along a grid map, at all bonds.

## Main Statements

* `LocalShift.Corr.pairCorrOn`, `PairCorrOn.corr`: the correspondence on the lattices and that over the sequences.
* `pairsMatch_of_corr`: pairs which correspond at all bonds correspond in the sense of `PairsMatch`.
* `exists_realCorrOn`: the transport of a gauge field on a set.
* `regularTermFamily_shift`: **the old regular terms along a shift**.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedUnit RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies WalkLocal GridMaps CubeGrid

variable {N : ℕ} [NeZero N]

/-! ### Shifts -/

namespace LocalShift

variable {n n' d : ℕ} {X : Set (Site n)}

/-- The shift of a smaller set, for a divisor of `d`. -/
def restrict (τ : LocalShift n n' d X) {Y : Set (Site n)} (hY : Y ⊆ X) {d' : ℕ} (hd : d' ∣ d) : LocalShift n n' d' Y where
  lift := τ.lift
  v := τ.v
  corner := τ.corner
  side := τ.side
  lift_spec x hx := τ.lift_spec x (hY hx)
  lift_box x hx := τ.lift_box x (hY hx)
  side_lt := τ.side_lt
  dvd μ := (Int.natCast_dvd_natCast.2 hd).trans (τ.dvd μ)

/-- A shift carries the points of a coarse lattice to points of the coarse lattice. -/
theorem inLat (τ : LocalShift n n' d X) {L j : ℕ} (hn : L ^ j ∣ n) (hd : L ^ j ∣ d) {x : Site n} (hx : x ∈ X) (h : Blocks.InLat L j x) : Blocks.InLat L j (τ.map x) := by
  intro μ
  obtain ⟨r, hr⟩ := h μ
  have h1 : ((τ.lift x μ : ℤ) : ZMod n) = ((L ^ j : ℕ) * r : ℤ) := (τ.lift_spec x hx μ).trans hr
  have h2 : ((L ^ j : ℕ) : ℤ) ∣ τ.lift x μ := by
    have h3 := (Int.natCast_dvd_natCast.2 hn).trans ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1)
    exact (dvd_sub_right (Dvd.intro _ rfl)).1 h3
  obtain ⟨s, hs⟩ := h2
  obtain ⟨t, ht⟩ := (Int.natCast_dvd_natCast.2 hd).trans (τ.dvd μ)
  exact ⟨s + t, congrArg (fun z : ℤ => (z : ZMod n')) (by rw [hs, ht, mul_add])⟩

end LocalShift

/-- The coordinates of a site on another lattice of the same size. -/
theorem intCast_eq_cast {n n₁ : ℕ} (e : n = n₁) {z : ℤ} {x : Site n} {μ : Fin 4} (h : (z : ZMod n) = x μ) : (z : ZMod n₁) = x.cast e μ := by
  subst e
  exact h

section GridMap

variable {S₁ S₂ : Scales} {e₁ e₂ : ℕ} {he₁ : e₁ ≤ S₁.mT} {he₂ : e₂ ≤ S₂.mT} {R₁ R₂ : ℕ} [NeZero R₁] [NeZero R₂] {d : ℕ} {Y : Set (Site S₁.size)}

/-- **The grid map of a shift**, over two sequences of domains, on a set of sites of the shift. -/
def LocalShift.toGridMap (τ : LocalShift S₁.size S₂.size d Y) (D₁ : DomainSeq S₁ e₁ he₁ R₁) (D₂ : DomainSeq S₂ e₂ he₂ R₂) (n : ℕ) (hd : S₁.L ^ (e₁ + n + 1) ∣ d)
    {X₀ : Set (Site (SequenceAverages.N0 D₁.toSeqDom))} (h₀ : X₀ ⊆ Site.cast D₁.size_eq_N0 '' Y) : GridMap D₁.toSeqDom D₂.toSeqDom n X₀ where
  map x := (τ.map (x.cast D₁.size_eq_N0.symm)).cast D₂.size_eq_N0
  σ := 1
  isId := false
  id_spec h := absurd h (by simp)
  lift x := τ.lift (x.cast D₁.size_eq_N0.symm)
  v := τ.v
  corner := τ.corner
  side := τ.side
  lift_spec _ x' hx' μ := by
    obtain ⟨x, hx, rfl⟩ := h₀ hx'
    rw [Site.cast_symm_cast]
    exact intCast_eq_cast _ (τ.lift_spec x hx μ)
  lift_box _ x' hx' μ := by
    obtain ⟨x, hx, rfl⟩ := h₀ hx'
    rw [Site.cast_symm_cast]
    exact τ.lift_box x hx μ
  side_lt _ := ⟨τ.side_lt.1.trans_eq D₁.size_eq_N0, τ.side_lt.2.trans_eq D₂.size_eq_N0⟩
  v_dvd _ μ := (Int.natCast_dvd_natCast.2 hd).trans (τ.dvd μ)
  map_spec _ x _ μ := (intCast_eq_cast D₂.size_eq_N0 (x := τ.map (x.cast D₁.size_eq_N0.symm)) rfl).symm

variable (τ : LocalShift S₁.size S₂.size d Y) (D₁ : DomainSeq S₁ e₁ he₁ R₁) (D₂ : DomainSeq S₂ e₂ he₂ R₂) {n : ℕ} (hd : S₁.L ^ (e₁ + n + 1) ∣ d)
  {X₀ : Set (Site (SequenceAverages.N0 D₁.toSeqDom))} (h₀ : X₀ ⊆ Site.cast D₁.size_eq_N0 '' Y)

theorem LocalShift.toGridMap_cast (x : Site S₁.size) : (τ.toGridMap D₁ D₂ n hd h₀).map (x.cast D₁.size_eq_N0) = (τ.map x).cast D₂.size_eq_N0 :=
  congrArg (fun y => (τ.map y).cast D₂.size_eq_N0) (Site.cast_symm_cast _ x)

/-- The image of a set of sites, over the sequences. -/
theorem LocalShift.toGridMap_image {U : Finset (Site S₁.size)} {U' : Finset (Site S₂.size)} :
    (τ.toGridMap D₁ D₂ n hd h₀).map '' (Site.cast D₁.size_eq_N0 '' (U : Set (Site S₁.size))) = Site.cast D₂.size_eq_N0 '' (U' : Set (Site S₂.size)) ↔ U.image τ.map = U' := by
  have h1 : (τ.toGridMap D₁ D₂ n hd h₀).map '' (Site.cast D₁.size_eq_N0 '' (U : Set (Site S₁.size))) = Site.cast D₂.size_eq_N0 '' ((U.image τ.map : Finset (Site S₂.size)) : Set (Site S₂.size)) := by
    rw [Finset.coe_image, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => τ.toGridMap_cast D₁ D₂ hd h₀ x
  rw [h1, (Set.image_injective.2 fun x y h => (Site.cast_inj _).1 h).eq_iff, Finset.coe_inj]

end GridMap

/-! ### Pairs along a grid map -/

section Pairs

variable {S S' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 S))}

/-- **The pairs `q` and `q'` correspond along a grid map**, at all bonds. -/
def PairCorrOn (τ : GridMap S S' n X₀) {X : Set (Tor (ellT S.L S.mT))} {X' : Set (Tor (ellT S'.L S'.mT))} (q : RetainedSmallField.PairOn (N := N) S X)
    (q' : RetainedSmallField.PairOn (N := N) S' X') : Prop :=
  ∀ μ x (h : (μ, x) ∈ supportBondSet S (fineSet S X)) (h' : (τ.σ μ, τ.map x) ∈ supportBondSet S' (fineSet S' X')),
    q'.1 ⟨(τ.σ μ, τ.map x), h'⟩ = q.1 ⟨(μ, x), h⟩ ∧ q'.2 ⟨(τ.σ μ, τ.map x), h'⟩ = q.2 ⟨(μ, x), h⟩

/-- The gauge fields `U` and `U'` correspond along a grid map. -/
def RealCorrOn (τ : GridMap S S' n X₀) {X : Set (Tor (ellT S.L S.mT))} {X' : Set (Tor (ellT S'.L S'.mT))} (U : SupportedConfig S (fineSet S X) N)
    (U' : SupportedConfig S' (fineSet S' X') N) : Prop :=
  ∀ μ x (h : (μ, x) ∈ supportBondSet S (fineSet S X)) (h' : (τ.σ μ, τ.map x) ∈ supportBondSet S' (fineSet S' X')), U' ⟨(τ.σ μ, τ.map x), h'⟩ = U ⟨(μ, x), h⟩

variable {τ : GridMap S S' n X₀} {X : Set (Tor (ellT S.L S.mT))} {X' : Set (Tor (ellT S'.L S'.mT))}

/-- Pairs which correspond at all bonds do so in the sense of the classes. -/
theorem pairsMatch_of_corr (hs : SameScales S S' n) (hW : fineSet S X ⊆ X₀) (hWW : τ.map '' fineSet S X = fineSet S' X') {q : RetainedSmallField.PairOn (N := N) S X}
    {q' : RetainedSmallField.PairOn (N := N) S' X'} {U : SupportedConfig S (fineSet S X) N} {U' : SupportedConfig S' (fineSet S' X') N} (hq : PairCorrOn τ q q') (hU : RealCorrOn τ U U') :
    PairsMatch τ (q, U) (q', U') := by
  have hb : ∀ {μ x}, x ∈ bondsOf (fineSet S X) μ → τ.map x ∈ bondsOf (fineSet S' X') (τ.σ μ) := fun h => (bond_map_iff τ hs hW hWW (hW h.1)).2 h
  refine ⟨fun μ x hx => ?_, fun μ x hx => ?_, fun μ x hx => ?_⟩
  · exact (configValue_on S' q'.1 (hb hx)).trans ((hq μ x hx (hb hx)).1.trans (configValue_on S q.1 hx).symm)
  · exact (formValue_on S' q'.2 (hb hx.1)).trans ((hq μ x hx.1 (hb hx.1)).2.trans (formValue_on S q.2 hx.1).symm)
  · exact (configValue_on S' U' (hb hx)).trans ((hU μ x hx (hb hx)).trans (configValue_on S U hx).symm)

/-- **The transport of a gauge field on a set.** -/
theorem exists_realCorrOn (hW : fineSet S X ⊆ X₀) (U : SupportedConfig S (fineSet S X) N) : ∃ U' : SupportedConfig S' (fineSet S' X') N, RealCorrOn τ U U' := by
  refine ⟨fun b' => if h : ∃ b : supportBondSet S (fineSet S X), (τ.σ b.1.1, τ.map b.1.2) = b'.1 then U h.choose else 1, fun μ x h h' => ?_⟩
  have h1 : ∃ b : supportBondSet S (fineSet S X), (τ.σ b.1.1, τ.map b.1.2) = (τ.σ μ, τ.map x) := ⟨⟨(μ, x), h⟩, rfl⟩
  refine (dite_eq_left h1).trans (congrArg U (Subtype.ext (Prod.ext ?_ ?_)))
  · exact τ.σ.injective (congrArg Prod.fst h1.choose_spec)
  · exact τ.injOn (hW h1.choose.2.1) (hW h.1) (congrArg Prod.snd h1.choose_spec)

end Pairs

section Lattice

variable {S₁ S₂ : Scales} {e₁ e₂ : ℕ} {he₁ : e₁ ≤ S₁.mT} {he₂ : e₂ ≤ S₂.mT} {R₁ R₂ : ℕ} [NeZero R₁] [NeZero R₂] {d : ℕ} {Y : Set (Site S₁.size)}
  {τ : LocalShift S₁.size S₂.size d Y} {D₁ : DomainSeq S₁ e₁ he₁ R₁} {D₂ : DomainSeq S₂ e₂ he₂ R₂} {n : ℕ} {hd : S₁.L ^ (e₁ + n + 1) ∣ d}
  {X₀ : Set (Site (SequenceAverages.N0 D₁.toSeqDom))} {h₀ : X₀ ⊆ Site.cast D₁.size_eq_N0 '' Y} {U : Finset (Site S₁.size)} {U' : Finset (Site S₂.size)} {X : Set (Tor (ellT S₁.L S₁.mT))} {X' : Set (Tor (ellT S₂.L S₂.mT))}

/-- **Pairs of the lattices which correspond do so over the sequences.** -/
theorem LocalShift.Corr.pairCorrOn {q : PairOn N U} {q' : PairOn N U'} (hq : τ.Corr q q') (hX : fineSet D₁.toSeqDom X = Site.cast D₁.size_eq_N0 '' (U : Set (Site S₁.size)))
    (hX' : fineSet D₂.toSeqDom X' = Site.cast D₂.size_eq_N0 '' (U' : Set (Site S₂.size))) :
    PairCorrOn (τ.toGridMap D₁ D₂ n hd h₀) (pairOnEquiv hX q) (pairOnEquiv hX' q') := by
  intro μ y h h'
  obtain ⟨x, rfl⟩ : ∃ x : Site S₁.size, x.cast D₁.size_eq_N0 = y := ⟨_, Site.cast_cast_symm _ y⟩
  have hb : (μ, x) ∈ bondsIn U := (cast_mem_supportBondSet_of_eq hX).1 h
  have e' : (((τ.toGridMap D₁ D₂ n hd h₀).σ μ, (τ.toGridMap D₁ D₂ n hd h₀).map (x.cast D₁.size_eq_N0)) : Fin 4 × Site (SequenceAverages.N0 D₂.toSeqDom)) = (μ, (τ.map x).cast D₂.size_eq_N0) :=
    Prod.ext rfl (τ.toGridMap_cast D₁ D₂ hd h₀ x)
  have hb' : (μ, τ.map x) ∈ bondsIn U' := (cast_mem_supportBondSet_of_eq hX').1 (e' ▸ h')
  have h1 : (bondsInEquivOfEq hX).symm ⟨(μ, x.cast D₁.size_eq_N0), h⟩ = ⟨(μ, x), hb⟩ := (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)
  have h2 : (bondsInEquivOfEq hX').symm ⟨_, h'⟩ = ⟨(μ, τ.map x), hb'⟩ := (Equiv.symm_apply_eq _).2 (Subtype.ext e')
  obtain ⟨h3, h4⟩ := hq μ x hb hb'
  exact ⟨(congrArg q'.U h2).trans (h3.trans (congrArg q.U h1).symm), (congrArg q'.J h2).trans (h4.trans (congrArg q.J h1).symm)⟩

/-- **Pairs over the sequences which correspond do so on the lattices.** -/
theorem PairCorrOn.corr {q : RetainedSmallField.PairOn (N := N) D₁.toSeqDom X} {q' : RetainedSmallField.PairOn (N := N) D₂.toSeqDom X'} (hq : PairCorrOn (τ.toGridMap D₁ D₂ n hd h₀) q q')
    (hX : fineSet D₁.toSeqDom X = Site.cast D₁.size_eq_N0 '' (U : Set (Site S₁.size))) (hX' : fineSet D₂.toSeqDom X' = Site.cast D₂.size_eq_N0 '' (U' : Set (Site S₂.size))) :
    τ.Corr ((pairOnEquiv hX).symm q) ((pairOnEquiv hX').symm q') := by
  intro μ x h h'
  have hb : (μ, x.cast D₁.size_eq_N0) ∈ supportBondSet D₁.toSeqDom (fineSet D₁.toSeqDom X) := (cast_mem_supportBondSet_of_eq hX).2 h
  have e' : (((τ.toGridMap D₁ D₂ n hd h₀).σ μ, (τ.toGridMap D₁ D₂ n hd h₀).map (x.cast D₁.size_eq_N0)) : Fin 4 × Site (SequenceAverages.N0 D₂.toSeqDom)) = (μ, (τ.map x).cast D₂.size_eq_N0) :=
    Prod.ext rfl (τ.toGridMap_cast D₁ D₂ hd h₀ x)
  have hb' : ((τ.toGridMap D₁ D₂ n hd h₀).σ μ, (τ.toGridMap D₁ D₂ n hd h₀).map (x.cast D₁.size_eq_N0)) ∈ supportBondSet D₂.toSeqDom (fineSet D₂.toSeqDom X') :=
    e'.symm ▸ (cast_mem_supportBondSet_of_eq hX').2 h'
  have h2 : bondsInEquivOfEq hX' ⟨(μ, τ.map x), h'⟩ = ⟨_, hb'⟩ := Subtype.ext e'.symm
  obtain ⟨h3, h4⟩ := hq μ _ hb hb'
  exact ⟨(congrArg q'.1 h2).trans h3, (congrArg q'.2 h2).trans h4⟩

end Lattice

/-! ### The old regular terms -/

section Terms

variable {C₁ C₂ : CubeSystem} {he₁ : C₁.eM ≤ C₁.mT} {he₂ : C₂.eM ≤ C₂.mT} {R₁ R₂ : ℕ} [NeZero R₁] [NeZero R₂] {D₁ : DomainSeq C₁.toScales C₁.eM he₁ R₁}
  {D₂ : DomainSeq C₂.toScales C₂.eM he₂ R₂} {d : ℕ} {Y : Set (Site C₁.size)} {n : ℕ} {hd : C₁.L ^ (C₁.eM + n + 1) ∣ d}
  {X₀ : Set (Site (SequenceAverages.N0 D₁.toSeqDom))} {h₀ : X₀ ⊆ Site.cast D₁.size_eq_N0 '' Y}

/-- **The old regular terms of two densities have the same values along a shift**, if the families agree on the small domains at the pairs of two families of sets. -/
theorem regularTermFamily_shift (τ : LocalShift C₁.size C₂.size d Y) (hL : C₂.L = C₁.L) {E₁ : (j : ℕ) → (hj : j ≤ C₁.k) → RegularFamily N (C₁.pi j hj) (C₁.cells j hj)}
    {E₂ : (j : ℕ) → (hj : j ≤ C₂.k) → RegularFamily N (C₂.pi j hj) (C₂.cells j hj)} {j : ℕ} (hjn : j ≤ n) (hj₁ : j + 1 ≤ C₁.k) (hj₂ : j + 1 ≤ C₂.k) {𝒮₁ : PairSets N (C₁.pi (j + 1) hj₁)}
    {𝒮₂ : PairSets N (C₂.pi (j + 1) hj₂)} {d' : ℕ} (hd' : d' ∣ d) (hE : (E₁ (j + 1) hj₁).Agrees (E₂ (j + 1) hj₂) 𝒮₁ 𝒮₂ d') {X : Set (Tor (ellT C₁.L C₁.mT))}
    (hX : IsLocDomain D₁.toSeqDom (j + 1) X) (hXY : fineSet D₁.toSeqDom X ⊆ Site.cast D₁.size_eq_N0 '' Y) {X' : Set (Tor (ellT C₂.L C₂.mT))} (hX' : IsLocDomain D₂.toSeqDom (j + 1) X')
    (hXX : (τ.toGridMap D₁ D₂ n hd h₀).map '' fineSet D₁.toSeqDom X = fineSet D₂.toSeqDom X') {x : Site (SequenceAverages.N0 D₁.toSeqDom)} (hx : x ∈ fineSet D₁.toSeqDom X)
    (hxT : D₁.toSeqDom.ef x ∈ D₁.toSeqDom.TL (j + 1)) {q : RetainedSmallField.PairOn (N := N) D₁.toSeqDom X} {q' : RetainedSmallField.PairOn (N := N) D₂.toSeqDom X'}
    (hqq : PairCorrOn (τ.toGridMap D₁ D₂ n hd h₀) q q')
    (hq : ∀ F (h : fineSet D₁.toSeqDom X = Site.cast D₁.size_eq_N0 '' ((C₁.pi (j + 1) hj₁).unionSites F : Set (Site C₁.size))), (pairOnEquiv h).symm q ∈ 𝒮₁ F)
    (hq' : ∀ F (h : fineSet D₂.toSeqDom X' = Site.cast D₂.size_eq_N0 '' ((C₂.pi (j + 1) hj₂).unionSites F : Set (Site C₂.size))), (pairOnEquiv h).symm q' ∈ 𝒮₂ F) :
    regularTermFamily D₂ E₂ (j + 1) X' q' (D₂.toSeqDom.ef ((τ.toGridMap D₁ D₂ n hd h₀).map x)) = regularTermFamily D₁ E₁ (j + 1) X q (D₁.toSeqDom.ef x) := by
  obtain ⟨F, hF, rfl, c, hc, hxc⟩ := exists_domain_point (D := D₁) hj₁ hX ⟨hxT, hx⟩
  obtain ⟨y, rfl⟩ : ∃ y : Site C₁.size, y.cast D₁.size_eq_N0 = x := ⟨_, Site.cast_cast_symm _ x⟩
  have hyc : y = (C₁.cells (j + 1) hj₁).centre c := Scales.emb_injective ((DomainSeq.ef_cast_eq_emb
      (D := D₁) y).symm.trans hxc)
  have hfs := D₁.ef_preimage_toTorus ((C₁.pi (j + 1) hj₁).unionSites F)
  have hyU : y ∈ (C₁.pi (j + 1) hj₁).unionSites F := hyc ▸ mem_pointsIn.1 hc
  have hyY : y ∈ Y := by
    obtain ⟨z, hz, h1⟩ := hXY hx
    exact (Site.cast_inj _).1 h1 ▸ hz
  -- the image of the point
  have hdvd : C₁.L ^ (j + 1) ∣ d := (pow_dvd_pow _ (by omega)).trans hd
  have hlat : Blocks.InLat C₁.L (j + 1) (τ.map y) := by
    refine τ.inLat ?_ hdvd hyY (Scales.emb_mem_T_iff.1 ((DomainSeq.ef_cast_eq_emb (D :=
        D₁) y).symm ▸ hxT))
    exact (pow_dvd_pow _ (hj₁.trans (Nat.le_add_left _ _))).trans (Dvd.intro_left _ rfl)
  have hxT' : D₂.toSeqDom.ef ((τ.toGridMap D₁ D₂ n hd h₀).map (y.cast D₁.size_eq_N0)) ∈ D₂.toSeqDom.TL (j + 1) := by
    rw [τ.toGridMap_cast, DomainSeq.ef_cast_eq_emb]
    exact Scales.emb_mem_T_iff.2 (hL.symm ▸ hlat)
  have hx' : (τ.toGridMap D₁ D₂ n hd h₀).map (y.cast D₁.size_eq_N0) ∈ fineSet D₂.toSeqDom X' := hXX ▸ Set.mem_image_of_mem _ hx
  obtain ⟨F', hF', rfl, c', hc', hxc'⟩ := exists_domain_point (D := D₂) hj₂ hX' ⟨hxT', hx'⟩
  have hyc' : τ.map y = (C₂.cells (j + 1) hj₂).centre c' := by
    rw [τ.toGridMap_cast, DomainSeq.ef_cast_eq_emb] at hxc'
    exact Scales.emb_injective hxc'
  have hfs' := D₂.ef_preimage_toTorus ((C₂.pi (j + 1) hj₂).unionSites F')
  rw [regularTermFamily_apply D₂ hj₂ E₂ hF' rfl hfs' q' c' hxc', regularTermFamily_apply D₁ hj₁ E₁ hF rfl hfs q c hxc]
  have hUY : ((C₁.pi (j + 1) hj₁).unionSites F : Set (Site C₁.size)) ⊆ Y := fun z hz => by
    obtain ⟨w, hw, h1⟩ := hXY (hfs.ge (Set.mem_image_of_mem _ hz))
    exact (Site.cast_inj _).1 h1 ▸ hw
  have himg : ((C₁.pi (j + 1) hj₁).unionSites F).image τ.map = (C₂.pi (j + 1) hj₂).unionSites F' :=
    (τ.toGridMap_image D₁ D₂ hd h₀).1 ((congrArg (Set.image _) hfs).symm.trans (hXX.trans hfs'))
  exact hE F (Cubes.mem_domains.2 hF) F' (Cubes.mem_domains.2 hF') (τ.restrict hUY hd') himg _ (hq F hfs) _ (hq' F' hfs') (hqq.corr hfs hfs') c c' (hyc ▸ hyU) (hyc ▸ hyc'.symm)

end Terms

end CoreLean.WilsonLoop

end
