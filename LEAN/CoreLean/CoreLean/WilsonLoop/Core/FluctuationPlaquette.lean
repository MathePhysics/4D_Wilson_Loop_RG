module

public import CoreLean.WilsonLoop.Core.PlaquetteCentralBond
public import CoreLean.WilsonLoop.Core.UnitAverageCrossing
public import CoreLean.WilsonLoop.Core.UnitLinearisingSecondOrder
public import CoreLean.WilsonLoop.GaugeGroup.ExpChartIdentity

/-!
# The plaquettes of the coordinates of the fluctuation are not constant

The coordinates `Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W` of the fluctuation (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:fluctuation-coordinates`) are read here on a
plaquette `p` whose bonds all lie in `𝖻'`.  For a connected group `G` the distance
`|Ψ(W, B̃)(∂p) - 1|` takes, on every neighbourhood of `B̃ = 0`, values different from any given
`c ≠ 0`.  The fluctuation is moved on one bond `b` of `𝖻'^*`, chosen such that one bond `b₀` of `p`
moves and the other three do not:

* if `p` has no central bond, `b = b₀` is a bond of `p`: `Ψ(W, B̃)(b₀) = e^{iB̃(b₀)} V^ref(b₀)`;
* if `p` has the central bond `b₀ = b_0(c)` of a bond `c`, it has no other one
  (`eq_of_plaqPosBond_eq_unitCentralBond`), and `b` is a bond off `p` which crosses from the one
  block of `c` to the other (`exists_crossing_of_plaqPosBond_eq_unitCentralBond`).  The derivative
  at `0` of `X ↦ B'_W(δ_b X)(b₀)` is `-(L q_c)⁻¹ L Q̃ δ_b`, an injective map of `𝔤`
  (`IsNearTrivialWith.eq_zero_of_unitQ_single_ofs_eq_zero`), so that `B'_W(δ_b X)(b₀)` covers a
  neighbourhood of `0` in `𝔤` by the inverse function theorem.

In both cases the value at `b₀` runs through `e^{iY} V^ref(b₀)` for all `Y` near `0`, and
`|Ψ(∂p) - 1| = |e^{iY} M - 1|` with a fixed `M ∈ G`, which is not constantly `c`
(`GaugeGroup.LieSpace.frequently_hs_expChart_mul_sub_one_ne`).

## Main statements

* `exists_hs_plaqHol_update_mul_sub_one`: `|U(∂p) - 1|` as a function of the value at one bond.
* `frequently_plaqDev_ne_of_nhds_le_map`: the non-constancy for a family of fields which moves one
  bond of the plaquette through a neighbourhood of its value.
* `IsCoordinateSetting.nhds_zero_le_map_linearisedField_single`: a crossing bond moves the central
  bond through a neighbourhood.
* `IsCoordinateSetting.frequently_plaqDev_glue_fluctCoord_ne`: the plaquettes of `Ψ(W, B̃)`.

## References

* Core `thm:fluctuation-coordinates`, `eq:fluctuation-coordinates`, `lem:unit-average-bond`(i),
  `def:step-setting`(ii).
-/

@[expose] public section

open Filter Function

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N}

/-! ### The holonomy of a plaquette as a function of one bond -/

/-- `|a W a⁻¹ - 1| = |W - 1|` for `a ∈ G`. -/
private theorem hs_conj_sub_one {a : GLN} (ha : a ∈ G.carrier) (W : GLN) :
    hs (((a * W * a⁻¹ : GLN) : Mat) - 1) = hs ((W : Mat) - 1) := by
  rw [← hs_unitary_mul (a : Mat) ((a⁻¹ : GLN) : Mat) ((W : Mat) - 1) (G.unitary a ha)
    (G.unitary _ (G.carrier.inv_mem ha))]
  congr 1
  simp [mul_sub, sub_mul]

/-- `|W⁻¹ - 1| = |W - 1|` for `W ∈ G`. -/
private theorem hs_inv_sub_one {W : GLN} (hW : W ∈ G.carrier) :
    hs (((W⁻¹ : GLN) : Mat) - 1) = hs ((W : Mat) - 1) := by
  simpa using SupportCont.hs_inv_sub_inv (G.unitary W hW) (G.unitary 1 G.carrier.one_mem)

/-- **`|U(∂p) - 1|` as a function of the value at one bond of `p`** (Core, `def:group`,
`eq:plaquette-test`): if the value `u_k` at the bond `k` is multiplied by `g ∈ G`, the distance is
`|g M - 1|` with an element `M` of `G` which does not depend on `g`: the holonomy, or its inverse,
is conjugate in `G` to `g M`, and the Hilbert–Schmidt norm is invariant under the unitary group. -/
theorem exists_hs_plaqHol_update_mul_sub_one {u : Fin 4 → GLN} (hu : ∀ k, u k ∈ G.carrier)
    (k : Fin 4) : ∃ M : G.carrier, ∀ g : G.carrier,
      hs ((plaqHol (update u k (g * u k)) : Mat) - 1) =
        hs (((g * M : G.carrier) : GLN) - 1 : Mat) := by
  have hi (k : Fin 4) := G.carrier.inv_mem (hu k)
  have hmul {a b : GLN} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) := G.carrier.mul_mem ha hb
  have hcongr {W W' : GLN} (h : W = W') : hs ((W : Mat) - 1) = hs ((W' : Mat) - 1) := by rw [h]
  fin_cases k
  · refine ⟨⟨u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹, hmul (hmul (hmul (hu 0) (hu 1)) (hi 2)) (hi 3)⟩,
      fun g ↦ hcongr ?_⟩
    simp [plaqHol, mul_assoc]
  · refine ⟨⟨u 1 * (u 2)⁻¹ * (u 3)⁻¹ * u 0, hmul (hmul (hmul (hu 1) (hi 2)) (hi 3)) (hu 0)⟩,
      fun g ↦ (hcongr ?_).trans (hs_conj_sub_one (hu 0) _)⟩
    simp [plaqHol, mul_assoc]
  · refine ⟨⟨u 2 * (u 1)⁻¹ * (u 0)⁻¹ * u 3, hmul (hmul (hmul (hu 2) (hi 1)) (hi 0)) (hu 3)⟩,
      fun g ↦ (hcongr ?_).trans ((hs_inv_sub_one (hmul (hmul (hu 3) (Subtype.prop _))
        (hi 3))).trans (hs_conj_sub_one (hu 3) _))⟩
    simp [plaqHol, mul_assoc]
  · refine ⟨⟨u 3 * u 2 * (u 1)⁻¹ * (u 0)⁻¹, hmul (hmul (hmul (hu 3) (hu 2)) (hi 1)) (hi 0)⟩,
      fun g ↦ (hcongr ?_).trans (hs_inv_sub_one (Subtype.prop _))⟩
    simp [plaqHol, mul_assoc]

variable {hG : G.LieInput} {r : ℝ}

/-- **The distance of a plaquette from `1` is not constant along a family of fields which moves one
bond of it through a neighbourhood** (connected `G`): let `U_X`, `X ∈ E`, be gauge fields which
equal `V` on the bonds of `p_{μν}(x)` other than the bond `k`, and `e^{i f(X)} V` there, with a
function `f` which maps the neighbourhoods of `X₀` onto neighbourhoods of `0 ∈ 𝔤`.  Then for every
`c ≠ 0` there are `X` arbitrarily near `X₀` with `|U_X(∂p) - 1| ≠ c`. -/
theorem frequently_plaqDev_ne_of_nhds_le_map [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    {n : ℕ} [NeZero n] {E : Type*} [TopologicalSpace E] {X₀ : E} {U : E → GField G n}
    {V : GField G n} {μ ν : Fin 4} {x : Site n} {k : Fin 4} {f : E → LieSpace hG}
    (hf : 𝓝 0 ≤ map f (𝓝 X₀))
    (hne : ∀ X, ∀ k' ≠ k, U X (plaqPosBond μ ν x k').1 (plaqPosBond μ ν x k').2 =
      V (plaqPosBond μ ν x k').1 (plaqPosBond μ ν x k').2)
    (hk : ∀ X, U X (plaqPosBond μ ν x k).1 (plaqPosBond μ ν x k).2 =
      expChart (f X) * V (plaqPosBond μ ν x k).1 (plaqPosBond μ ν x k).2)
    {c : ℝ} (hc : c ≠ 0) : ∃ᶠ X in 𝓝 X₀, (plaqDev (U X) (x, μ, ν) : ℝ) ≠ c := by
  obtain ⟨M, hM⟩ := exists_hs_plaqHol_update_mul_sub_one (G := G)
    (u := plaqRestrict V.toConfig μ ν x) (fun k ↦ (V _ _).2) k
  refine (frequently_map.1 ((frequently_hs_expChart_mul_sub_one_ne (hG := hG) hr M hc).filter_mono
    hf)).mono fun X hX ↦ ?_
  rw [coe_plaqDev, plaq_eq_plaqHol]
  refine ne_of_eq_of_ne ?_ hX
  rw [← hM]
  congr 3
  refine congrArg plaqHol (funext fun k' ↦ ?_)
  by_cases h : k' = k
  · subst h
    rw [update_self]
    exact congrArg Subtype.val (hk X)
  · rw [update_of_ne h]
    exact congrArg Subtype.val (hne X k' h)

/-! ### The coordinates of the fluctuation -/

variable {m : ℕ} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}

/-- **A crossing bond moves the central bond through a neighbourhood** (Core,
`thm:fluctuation-coordinates`, `eq:fluctuation-coordinates`): let `c ∈ 𝖼'`, and let `b` be a bond of
`𝖻'^*` which crosses from the block of `c_-` to that of `c_+`, `b = (c_μ, L c_- + v)`.  The value
at the central bond `b_0(c)` of `B'_W(δ_b X)`, the function `B̃` being carried by `b`, covers a
neighbourhood of `0 ∈ 𝔤` when `X` runs through a neighbourhood of `0`.  Its derivative at `0` is
that of `C δ_b X`, i.e. `-(L q_c)⁻¹ (L Q̃ δ_b X)(c)`, which is injective in `X`. -/
theorem IsCoordinateSetting.nhds_zero_le_map_linearisedField_single {F : Config N (L * m)}
    {V : GField G (L * m)} (hS : IsCoordinateSetting G r S F V.toConfig) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 3 ≤ m) {c : Fin 4 × Site m} (hc : c ∈ S.coarse) {v : Fin 4 → ℤ}
    (hv : AxialReference.InM (L / 2) v) (hvc : v c.1 = (L / 2 : ℕ))
    (hb : (c.1, ofs (scaleSite L c.2) v) ∈ S.starBonds) :
    𝓝 0 ≤ map (fun X : LieSpace hG ↦ linearisedField hG r L S V.toConfig (Pi.single ⟨_, hb⟩ X)
      ⟨unitCentralBond L c, S.unitCentralBond_mem c hc⟩) (𝓝 0) := by
  have : NeZero m := ⟨by omega⟩
  set b : S.starBonds := ⟨_, hb⟩
  set b₀ : S.fine := ⟨unitCentralBond L c, S.unitCentralBond_mem c hc⟩
  have hR := IsRealCoordinateSetting.of_gField hS
  set D := fderiv ℝ (linearisedField hG r L S V.toConfig) 0
  set ι := ContinuousLinearMap.single ℝ (fun _ : S.starBonds ↦ LieSpace hG) b
  set T : LieSpace hG →L[ℝ] LieSpace hG := ContinuousLinearMap.proj (R := ℝ) b₀ ∘L D ∘L ι
  have hD : HasStrictFDerivAt (fun X ↦ linearisedField hG r L S V.toConfig (Pi.single b X) b₀) T
      0 := by
    have h : HasStrictFDerivAt (linearisedField hG r L S V.toConfig) D (ι 0) := by
      rw [map_zero]
      exact (hS.contDiffAt_linearisedField_zero hr hL hm).hasStrictFDerivAt_fderiv (by norm_num)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S.fine ↦ LieSpace hG)
      b₀).hasStrictFDerivAt.comp 0 (h.comp 0 ι.hasStrictFDerivAt)
  have hT : Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun X hX ↦ val_injective ?_
    have h1 := congrFun₂ (hR.lieForm_fderiv_linearisedField_zero (hG := hG) hr hL hm
      (Pi.single b X)) (unitCentralBond L c).1 (unitCentralBond L c).2
    have h2 : lieForm hG S.fine (D (Pi.single b X)) (unitCentralBond L c).1
        (unitCentralBond L c).2 = 0 :=
      (lieForm_apply_of_mem _ b₀.2).trans ((congrArg val hX).trans (map_zero _))
    have h4 : Form1.single b.1 (val X) (unitCentralBond L c).1 (unitCentralBond L c).2 = 0 :=
      Form1.single_apply_of_ne _ ((CoordinateSets.mem_starBonds.1 hb).2 c hc)
    rw [h2, lieForm_single, unitProj_apply, Pi.sub_apply, Pi.sub_apply,
      unitH_apply_unitCentralBond hL hc, h4, zero_sub, eq_comm, neg_eq_zero] at h1
    have hq := hS.isUnit_unitQc hr hL (by omega) hc
    have h3 := congrArg ((L : ℂ) • unitQc r L V.toConfig c) h1
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hq, one_apply_eq_self, map_zero] at h3
    obtain ⟨u, A, h⟩ := hS.near c hc
    rw [map_zero]
    exact h.eq_zero_of_unitQ_single_ofs_eq_zero hr hL (by omega) hv hvc
      ((smul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero (R := ℂ).2 hL.pos.ne'))
  have h0 : linearisedField hG r L S V.toConfig (Pi.single b (0 : LieSpace hG)) b₀ = 0 := by
    have h := hS.unitLinearising_zero hr hL (by omega)
    rw [Pi.single_zero, linearisedField, linearisedForm, map_zero, map_zero, h]
    exact map_zero _
  have hmap := hD.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hT))
  rw [h0] at hmap
  exact hmap.ge

/-- **The plaquettes of `Ψ(W, B̃)` are not constant near `B̃ = 0`** (Core,
`thm:fluctuation-coordinates`; [WL] `sec:reference-gas`), for a connected group `G`, an odd `L ≥ 3`
and a block lattice with at least three points per side: at a reference field `V^ref = V` which
forms a setting of the coordinates, for every plaquette `p_{μν}(x)` whose bonds lie in `𝖻'` and
every `c ≠ 0`, there are `B̃` arbitrarily near `0` with `|Ψ(W, B̃)(∂p) - 1| ≠ c`, the field
`Ψ(W, B̃)` being completed by any field `F'` off `𝖻'`.  The set `𝖻'` is asked to contain the bonds
which cross from block to block at the bonds of `𝖼'` (`hfine`), as the set of all bonds does.  See
the module docstring for the two cases. -/
theorem IsCoordinateSetting.frequently_plaqDev_glue_fluctCoord_ne [ConnectedSpace G.carrier]
    {F : Config N (L * m)} {V : GField G (L * m)} (hS : IsCoordinateSetting G r S F V.toConfig)
    (hr : G.IsLogRadius r) (hL : Odd L) (hL3 : 3 ≤ L) (hm : 3 ≤ m) (F' : GField G (L * m))
    {μ ν : Fin 4} (hμν : μ ≠ ν) {x : Site (L * m)} (hp : ∀ k, plaqPosBond μ ν x k ∈ S.fine)
    (hfine : ∀ c ∈ S.coarse, ∀ v, AxialReference.InM (L / 2) v → v c.1 = (L / 2 : ℕ) →
      (c.1, ofs (scaleSite L c.2) v) ∈ S.fine) {c : ℝ} (hc : c ≠ 0) :
    ∃ᶠ B : S.starBonds → LieSpace hG in 𝓝 0,
      (plaqDev (GField.glue S.fine (fluctCoord hG r L S V B) F') (x, μ, ν) : ℝ) ≠ c := by
  have hinj := plaqPosBond_injective (x := x) (n := L * m) (by nlinarith) hμν
  -- it is enough to move `B̃` at one star bond
  suffices h : ∃ b : S.starBonds, ∃ᶠ X : LieSpace hG in 𝓝 0,
      (plaqDev (GField.glue S.fine (fluctCoord hG r L S V (Pi.single b X)) F') (x, μ, ν) : ℝ) ≠
        c by
    obtain ⟨b, h⟩ := h
    have hι : Tendsto (fun X : LieSpace hG ↦ (Pi.single b X : S.starBonds → LieSpace hG)) (𝓝 0)
        (𝓝 0) := (continuous_single b).tendsto' 0 0 (Pi.single_zero b)
    exact hι.frequently h
  have hglue (u : S.fine → G.carrier) (k : Fin 4) :
      GField.glue S.fine u F' (plaqPosBond μ ν x k).1 (plaqPosBond μ ν x k).2 = u ⟨_, hp k⟩ :=
    GField.glue_of_mem (hp k)
  -- off the bond `b`, the star bonds do not move
  have hoff (b : S.starBonds) (X : LieSpace hG) (k : Fin 4) (hk : plaqPosBond μ ν x k ∈ S.starBonds)
      (hkb : plaqPosBond μ ν x k ≠ b.1) :
      GField.glue S.fine (fluctCoord hG r L S V (Pi.single b X)) F' (plaqPosBond μ ν x k).1
        (plaqPosBond μ ν x k).2 = V (plaqPosBond μ ν x k).1 (plaqPosBond μ ν x k).2 := by
    rw [hglue, fluctCoord_apply_of_mem_starBonds _ _ _ hk,
      Pi.single_eq_of_ne fun e ↦ hkb (congrArg Subtype.val e), expChart_zero, one_mul]
  by_cases hcen : ∃ k, ∃ e ∈ S.coarse, unitCentralBond L e = plaqPosBond μ ν x k
  · -- the plaquette has the central bond of `e`: move a crossing bond of `e` off the plaquette
    obtain ⟨k, e, he, hek⟩ := hcen
    obtain ⟨v, hv, hve, hvcen, hvp⟩ :=
      exists_crossing_of_plaqPosBond_eq_unitCentralBond hL3 (by omega) hek.symm
    have hb : (e.1, ofs (scaleSite L e.2) v) ∈ S.starBonds :=
      CoordinateSets.mem_starBonds.2 ⟨hfine e he v hv hve, fun c' _ ↦ hvcen c'⟩
    refine ⟨⟨_, hb⟩, frequently_plaqDev_ne_of_nhds_le_map hr (V := V) (k := k)
      (hS.nhds_zero_le_map_linearisedField_single hr hL hm he hv hve hb)
      (fun X k' hk' ↦ hoff _ X k' (CoordinateSets.mem_starBonds.2 ⟨hp k', fun c' _ h ↦ hk' ?_⟩)
        (hvp k')) (fun X ↦ ?_) hc⟩
    · exact eq_of_plaqPosBond_eq_unitCentralBond hL hL3 hμν h.symm hek.symm
    · rw [hglue, fluctCoord_apply]
      simp only [hek]
  · -- no bond of the plaquette is central: move its first bond
    push Not at hcen
    have hstar (k : Fin 4) : plaqPosBond μ ν x k ∈ S.starBonds :=
      CoordinateSets.mem_starBonds.2 ⟨hp k, hcen k⟩
    refine ⟨⟨_, hstar 0⟩, frequently_plaqDev_ne_of_nhds_le_map hr (V := V) (k := 0) (f := id)
      (by rw [map_id]) (fun X k' hk' ↦ hoff _ X k' (hstar k') fun h ↦ hk' (hinj h))
      (fun X ↦ ?_) hc⟩
    rw [hglue, fluctCoord_apply_of_mem_starBonds _ _ _ (hstar 0),
      Pi.single_eq_same, id]

end CoreLean.WilsonLoop
