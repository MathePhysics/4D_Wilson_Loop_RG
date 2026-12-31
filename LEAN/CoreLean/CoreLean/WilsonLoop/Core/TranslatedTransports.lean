module

public import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
public import CoreLean.WilsonLoop.Core.CurlAverage
public import CoreLean.WilsonLoop.Core.Locality

/-!
# The transports of a path and of its translate

Let `U` be a gauge field of `T^{(j)}` with small plaquettes and `V = M(U)` its average, on
`T^{(j+1)}`. A path `γ` of `T^{(j+1)}` is also a path `[γ]` of `T^{(j)}`, `L` bonds for each of its
bonds (`finePath`). If `π` is a path of `T^{(j)}` from the first point of `γ`, `π'` its translate to
the end of `γ` and `γ_z` the translate of `[γ]` to the end `z` of `π`, then

`‖V(γ) U(π') - U(π) U(γ_z)‖ ≤ |γ| (2π + 4) √N L² ω`

for `|π| ≤ 4L`, with `ω` a bound of the plaquettes of `U` near `γ` (Supplement,
`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `eq:translated-transports`). So an average of
transported values has, up to the plaquettes, the modulus of continuity of the values.

## Main definitions

* `CoreLean.MultiscaleAverages.finePath`: the path `[γ]`.
* `CoreLean.MultiscaleAverages.IsRegularAverage G U V X Y ω`: `U` is a gauge field with plaquettes
  at most `ω` on `Y`, `V` is its average on the bonds of `X`, and `Y` contains the points within the
  distance `6L` of `X` (the setting of `lem:regular-averages`, with `Y = X⁺`).

## Main statements

* `CoreLean.LatticePaths.norm_hol_mul_hol_shift_sub_le`: the surface swept by a path along another.
* `CoreLean.MultiscaleAverages.isShortest_finePath_shift`: the translates of `[γ]` are shortest
  paths if `γ` is one.
* `CoreLean.MultiscaleAverages.IsRegularAverage.norm_hol_mul_hol_sub_le`:
  **`eq:translated-transports`**.

## References

* Supplement, `lem:regular-averages`, `eq:translated-transports`, `def:regular-families`.
* Core, `def:average`, `lem:average-domain`(i), `lem:block-holonomies`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LatticePaths

/-! ### Products of unitary matrices and swept surfaces -/

/-- Products of unitary matrices are as close as their factors. -/
theorem norm_mul_sub_mul_le_of_isU {a a' b b' : GLN} (ha : IsU a) (hb : IsU b') :
    ‖((a * b : GLN) : Mat) - (a' * b' : GLN)‖ ≤ ‖(a : Mat) - a'‖ + ‖(b : Mat) - b'‖ := by
  have e : ((a * b : GLN) : Mat) - (a' * b' : GLN) =
      ((a : Mat) - a') * b' + a * ((b : Mat) - b') := by
    push_cast
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans_eq ?_
  rw [CStarRing.norm_mul_mem_unitary _ hb, CStarRing.norm_mem_unitary_mul _ ha]

variable {n : ℕ} [NeZero n] {U : Config N n}

omit [NeZero n] in
theorem mem_map_shift {π : List (Bond n)} {v : Site n} {t : Bond n} :
    t ∈ π.map (Bond.shift · v) ↔ ∃ t₀ ∈ π, t₀.shift v = t := List.mem_map

/-- **The surface swept by a path `π` along a path `σ`** (Supplement, the proof of
`eq:translated-transports`; Core, `lem:block-holonomies`(i)): both paths start at `z`, the
plaquettes with corners in `R` are at most `β`, and `R` contains the corners of the squares between
the translates of `π` along `σ`. -/
theorem norm_hol_mul_hol_shift_sub_le (hU : U.IsGaugeField) {R : Set (Site n)} {β : ℝ}
    (hβ : 0 ≤ β) (hP : PlaqBound U R β) {π : List (Bond n)} {z : Site n} (hπ : Chain z π) :
    ∀ (σ : List (Bond n)) (s : Site n), Chain s σ →
      (∀ t ∈ σ, LadderIn R (dvec t.dir t.pos) (π.map (Bond.shift · (t.site - z)))) →
      ‖((U.hol σ * U.hol (π.map (Bond.shift · (endpt s σ - z))) : GLN) : Mat) -
          (U.hol (π.map (Bond.shift · (s - z))) *
            U.hol (σ.map (Bond.shift · (endpt z π - z))) : GLN)‖ ≤ σ.length * (π.length * β)
  | [], s, _, _ => by simp [endpt]
  | t :: σ, s, ⟨hs, hσ⟩, hR => by
    subst hs
    have ih := norm_hol_mul_hol_shift_sub_le hU hβ hP hπ σ t.plus hσ fun t' ht' ↦
      hR t' (List.mem_cons_of_mem _ ht')
    have hc : Chain t.site (π.map (Bond.shift · (t.site - z))) := by
      simpa using chain_shift (t.site - z) π z hπ
    have hl := ladder hU hβ hP t.dir t.pos _ t.site hc (hR t List.mem_cons_self)
    have he : endpt t.site (π.map (Bond.shift · (t.site - z))) = t.site + (endpt z π - z) := by
      have := endpt_shift (t.site - z) π z
      rw [add_sub_cancel] at this
      rw [this]
      abel
    have hp : t.site - z + dvec t.dir t.pos = t.plus - z := by
      rw [← show t.site + dvec t.dir t.pos = t.plus from (rung_plus t.site t.dir t.pos).symm]
      abel
    rw [LatticeKappa.norm_mul_inv_sub_one'' ((hol_isU hU _).mul (val_isU hU _)), map_shift_shift,
      hp, he, List.length_map] at hl
    have h₁ := norm_mul_sub_mul_le_of_isU (a := U.val t) (a' := U.val t)
      (b := U.hol σ * U.hol (π.map (Bond.shift · (endpt t.plus σ - z))))
      (b' := U.hol (π.map (Bond.shift · (t.plus - z))) *
        U.hol (σ.map (Bond.shift · (endpt z π - z))))
      (val_isU hU t) ((hol_isU hU _).mul (hol_isU hU _))
    have h₂ := norm_mul_sub_mul_le_of_isU
      (a := U.val t * U.hol (π.map (Bond.shift · (t.plus - z))))
      (a' := U.hol (π.map (Bond.shift · (t.site - z))) * U.val (t.shift (endpt z π - z)))
      (b := U.hol (σ.map (Bond.shift · (endpt z π - z))))
      (b' := U.hol (σ.map (Bond.shift · (endpt z π - z))))
      ((val_isU hU t).mul (hol_isU hU _)) (hol_isU hU _)
    rw [sub_self, norm_zero] at h₁ h₂
    simp only [hol_cons, List.map_cons, endpt, List.length_cons, Nat.cast_succ]
    simp only [mul_assoc] at h₁ h₂ ⊢
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have hl' : ‖((U.val t * U.hol (π.map (Bond.shift · (t.plus - z))) : GLN) : Mat) -
        (U.hol (π.map (Bond.shift · (t.site - z))) * U.val (t.shift (endpt z π - z)) : GLN)‖ ≤
          π.length * β := hl
    linarith

end LatticePaths

namespace MultiscaleAverages

open LatticePaths Transports Blocks BlockHolonomies RelativeAverage AxialReference WilsonLoop

variable {h m k j : ℕ}

local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)

/-! ### A path of the coarse lattice on the fine lattice -/

/-- **The path `[γ]`** (Supplement, the proof of `lem:regular-averages`): a path of `T^{(j+1)}` as a
path of `T^{(j)}`, with the `L` consecutive bonds of each bond. -/
def finePath (γ : List (Bond Coarse)) : List (Bond Fine) :=
  γ.flatMap fun b ↦ seg b.dir b.pos (up h m k j b.site) (2 * h + 1)

theorem up_plus (hj : j < k) (b : Bond Coarse) :
    up h m k j b.plus = up h m k j b.site + (2 * h + 1) • dvec b.dir b.pos := by
  have hneg (e : Site Coarse) : up h m k j (b.site - e) = up h m k j b.site - up h m k j e :=
    eq_sub_of_add_eq (by rw [← LevelsBridge.up_add h m k j hj, sub_add_cancel])
  rcases b with ⟨x, μ, _ | _⟩
  · simpa [Bond.plus, dvec, RetainedUnit.up_unit, sub_eq_add_neg] using hneg (unit _ μ)
  · simp [Bond.plus, dvec, LevelsBridge.up_add h m k j hj, RetainedUnit.up_unit]

theorem chain_finePath (hj : j < k) : ∀ (γ : List (Bond Coarse)) (y : Site Coarse), IsPath y γ →
    Chain (up h m k j y) (finePath γ) ∧ endpt (up h m k j y) (finePath γ) = up h m k j (pend y γ)
  | [], _, _ => ⟨trivial, rfl⟩
  | b :: γ, y, ⟨hb, hγ⟩ => by
    subst hb
    have ih := chain_finePath hj γ b.plus hγ
    rw [up_plus hj] at ih
    have e : finePath (b :: γ) =
        seg b.dir b.pos (up h m k j b.site) (2 * h + 1) ++ finePath γ := rfl
    rw [e]
    exact ⟨chain_append _ _ _ (chain_seg _ _ _ _) (by rw [endpt_seg]; exact ih.1),
      by rw [endpt_append, endpt_seg]; exact ih.2⟩

theorem length_finePath (γ : List (Bond Coarse)) :
    (finePath γ).length = (2 * h + 1) * γ.length := by
  simp [finePath, List.length_flatMap, length_seg, mul_comm]

/-- The bonds of `[γ]` lie on the segments of the bonds of `γ`. -/
theorem exists_of_mem_finePath {γ : List (Bond Coarse)} {t : Bond Fine} (ht : t ∈ finePath γ) :
    ∃ b ∈ γ, ∃ i < 2 * h + 1, t.site = up h m k j b.site + i • dvec b.dir b.pos ∧
      t.plus = up h m k j b.site + (i + 1) • dvec b.dir b.pos := by
  obtain ⟨b, hb, ht⟩ := List.mem_flatMap.1 ht
  exact ⟨b, hb, mem_seg_iff ht⟩

/-- The displacement of two sites of `T^{(j+1)}` in the units of `T^{(j)}`. -/
theorem displacement_up_add (hj : j < k) (y y' : Site Coarse) (w : Site Fine) :
    displacement (up h m k j y + w) (up h m k j y' + w) =
      fun ν ↦ ((2 * h + 1 : ℕ) : ℤ) * displacement y y' ν := by
  funext ν
  have hu : up h m k j y' =
      ofs (up h m k j y) fun ν ↦ AxialStraightLattice.Lz h * displacement y y' ν := by
    rw [← LevelsBridge.up_ofs h m k j hj, ofs_displacement]
  have e : (up h m k j y' + w) ν - (up h m k j y + w) ν =
      ((((2 * h + 1 : ℕ) : ℤ) * displacement y y' ν : ℤ) : ZMod Fine) := by
    rw [hu, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub, ofs, Pi.add_apply,
      add_sub_cancel_left]
    rfl
  have hI := ZMod.valMinAbs_mem_Ioc (y' ν - y ν)
  have hN : (Fine : ℤ) = ((2 * h + 1 : ℕ) : ℤ) * Coarse := by exact_mod_cast nn_succ h m k j hj
  have hL : (0 : ℤ) < ((2 * h + 1 : ℕ) : ℤ) := by positivity
  rw [displacement, e]
  refine valMinAbs_intCast ?_ ?_
  · have := hI.1
    rw [hN]
    simp only [displacement]
    nlinarith
  · have := hI.2
    rw [hN]
    simp only [displacement]
    nlinarith

/-- The distance of two sites of `T^{(j+1)}` in the units of `T^{(j)}`. -/
theorem d1_up_add (hj : j < k) (y y' : Site Coarse) (w : Site Fine) :
    d1 (up h m k j y + w) (up h m k j y' + w) = (2 * h + 1) * d1 y y' := by
  simp only [d1, ← natAbs_displacement, Finset.mul_sum, displacement_up_add hj, Int.natAbs_mul,
    Int.natAbs_natCast]

/-- The two notions of a path agree; the converse is upstream's `SFBounds.chain_of_isPath`. -/
theorem isPath_of_chain {n : ℕ} : ∀ (γ : List (Bond n)) (s : Site n), Chain s γ → IsPath s γ
  | [], _, _ => trivial
  | _ :: γ, _, ⟨hb, hγ⟩ => ⟨hb, isPath_of_chain γ _ hγ⟩

/-- **The translates of `[γ]` are shortest paths** if `γ` is a shortest path. -/
theorem isShortest_finePath_shift (hj : j < k) {y y' : Site Coarse} {γ : List (Bond Coarse)}
    (hγ : IsShortest y y' γ) (w : Site Fine) :
    IsShortest (up h m k j y + w) (up h m k j y' + w) ((finePath γ).map (Bond.shift · w)) := by
  have hc := chain_finePath (h := h) hj γ y hγ.1
  refine ⟨isPath_of_chain _ _ (chain_shift w _ _ hc.1), ?_, ?_⟩
  · rw [← SFBounds.endpt_eq_pend, endpt_shift, hc.2, hγ.2.1]
  · rw [List.length_map, length_finePath, hγ.2.2, d1_up_add hj]

/-- A straight segment leaves its first point by at most its length. -/
theorem dinf_add_nsmul_dvec_le {n : ℕ} [NeZero n] (x : Site n) (ρ : Fin 4) (s : Bool) (i : ℕ) :
    dinf (x + i • dvec ρ s) x ≤ i := by
  refine Finset.sup_le fun ν _ ↦ ?_
  have e : (x + i • (dvec ρ s : Site n)) ν - x ν =
      ((zi s i * (Pi.single ρ 1 : Fin 4 → ℤ) ν : ℤ) : ZMod n) := by
    rw [nsmul_dvec, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul]
    congr 1
    simp [unit, Pi.single_apply]
  rw [e]
  refine (cd_intCast_le _).trans ?_
  rcases eq_or_ne ν ρ with rfl | hν <;> cases s <;> simp_all [zi]

/-- The number `(2π + 4) √N L²` of `eq:translated-transports`: `C_M = 2π √N L²` for the average
(Core, `lem:average-domain`(i)) and `4 √N L²` for the surface swept by the path. -/
def translateConst (N h : ℕ) : ℝ := (2 * Real.pi + 4) * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2

theorem translateConst_nonneg (N h : ℕ) : 0 ≤ translateConst N h := by
  rw [translateConst]
  positivity

/-! ### The setting of the averages at a regular gauge field -/

/-- **The average of a regular gauge field on a set** (Supplement, `lem:regular-averages`,
`def:regular-families`(i)): `Y` contains the points of `T^{(j)}` within the distance `6L` of the set
`X` of sites of `T^{(j+1)}`, `U` is a gauge field with plaquettes at most `ω` on `Y`, and `V = M(U)`
on the bonds of `X`. In the Supplement `Y = X⁺` and `ω = α_r (a_{-1}/a_j)²`. -/
structure IsRegularAverage (G : GaugeGroup N) (U : Config N Fine) (V : Config N Coarse)
    (X : Finset (Site Coarse)) (Y : Finset (Site Fine)) (ω : ℝ) : Prop where
  isGField : LatticeKappa.IsGField G U
  nonneg : 0 ≤ ω
  plaq_le : PlaqBoundHS U Y ω
  collar : ∀ z ∈ X, ∀ x, dinf x (up h m k j z) ≤ 6 * (2 * h + 1) → x ∈ Y
  avg_eq : ∀ κ z, z ∈ X → z + unit _ κ ∈ X → V κ z = avgM U (up h m k j z) κ h

namespace IsRegularAverage

variable {G : GaugeGroup N} {U : Config N (nn h m k j)} {V : Config N (nn h m k (j + 1))}
  {X : Finset (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω r : ℝ}

theorem ofs_mem (H : IsRegularAverage G U V X Y ω) {z : Site Coarse} (hz : z ∈ X)
    {v : Fin 4 → ℤ} (hv : ∀ σ, (v σ).natAbs ≤ 6 * (2 * h + 1)) : ofs (up h m k j z) v ∈ Y :=
  H.collar z hz _ <| Finset.sup_le fun σ _ ↦ by
    simpa [ofs] using (cd_intCast_le (N := Fine) (v σ)).trans (hv σ)

theorem plaqBound (H : IsRegularAverage G U V X Y ω) : PlaqBound U Y (Real.sqrt N * ω) :=
  fun _ _ _ _ hz ↦ (opNorm_le_sqrt_mul_hs _).trans
    (mul_le_mul_of_nonneg_left (H.plaq_le _ _ _ hz) (Real.sqrt_nonneg _))

/-- The blocks of the ends of a bond of `X`, and the box of the bond, lie in `Y`. -/
theorem boxR_subset (H : IsRegularAverage G U V X Y ω) {z : Site Coarse} (hz : z ∈ X)
    (μ : Fin 4) : boxR (up h m k j z) (loB h) (hiB h μ) ⊆ (Y : Set (Site Fine)) := by
  rintro _ ⟨v, hv, rfl⟩
  refine H.ofs_mem hz fun σ ↦ ?_
  have := hv σ
  simp only [loB, hiB] at this
  split_ifs at this <;> omega

/-- The two blocks of a bond of `X` lie in `Y`. -/
theorem regB_union_subset (H : IsRegularAverage G U V X Y ω) {z : Site Coarse} (hz : z ∈ X)
    (κ : Fin 4) : RegB (up h m k j z) h ∪ RegB (cPlus (up h m k j z) κ h) h ⊆
      (Y : Set (Site Fine)) := by
  rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact H.ofs_mem hz fun σ ↦ by have := hv σ; omega
  · rw [cPlus, ofs_ofs]
    refine H.ofs_mem hz fun σ ↦ ?_
    have := hv σ
    rcases eq_or_ne σ κ with rfl | hσ
    · rw [Pi.add_apply, Pi.single_eq_same]
      omega
    · rw [Pi.add_apply, Pi.single_eq_of_ne hσ]
      omega

/-- The average on a bond of `X` against the straight path (Core, `lem:average-domain`(i)), and its
unitarity. -/
theorem norm_apply_sub_hol_seg_le (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ r)
    {κ : Fin 4} {z : Site Coarse} (hz : z ∈ X) (hz' : z + unit _ κ ∈ X) :
    IsU (V κ z) ∧ ‖(V κ z : Mat) - U.hol (seg κ true (up h m k j z) (2 * h + 1))‖ ≤
      2 * Real.pi * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω := by
  have hc : (4 * ((2 * h + 1 : ℕ) : ℝ) * h + 6 * (h : ℝ) ^ 2) ≤ 4 * (2 * h + 1 : ℕ) ^ 2 := by
    push_cast
    nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hβ : 0 ≤ Real.sqrt N * ω := mul_nonneg (Real.sqrt_nonneg _) H.nonneg
  have hcβ := mul_le_mul_of_nonneg_right hc hβ
  have hle := norm_avgM_sub_hol_segZ_le hG hr H.isGField (y := up h m k j z) (μ := κ) hβ
    (plaqBound_mono (H.boxR_subset hz κ) H.plaqBound) (hcβ.trans (by linarith))
  rw [H.avg_eq κ z hz hz']
  refine ⟨G.unitary _ (avgM_mem_of_log_radius G G.isClosed_mats
    (fun _ ↦ hr.smul_logM_mem_lie) U H.isGField _ κ h fun x Γ Γ' ↦ ?_), ?_⟩
  · refine (loop_close H.isGField.gauge H.nonneg _ κ (H.plaq_le.mono (H.regB_union_subset hz κ)
      le_rfl) x Γ Γ').2.trans (by push_cast at hω ⊢; exact hω)
  · refine hle.trans ?_
    have := mul_le_mul_of_nonneg_left hcβ (by positivity : 0 ≤ Real.pi / 2)
    linarith

/-- `norm_apply_sub_hol_seg_le` for the bonds of both orientations. -/
theorem norm_val_sub_hol_seg_le (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hj : j < k) (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ r) {b : Bond Coarse} (hb : b.site ∈ X)
    (hb' : b.plus ∈ X) : IsU (V.val b) ∧
      ‖(V.val b : Mat) - U.hol (seg b.dir b.pos (up h m k j b.site) (2 * h + 1))‖ ≤
        2 * Real.pi * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω := by
  rcases b with ⟨z, κ, _ | _⟩
  · set y : Site Coarse := z - unit _ κ with hy
    have hz : z = y + unit _ κ := (sub_add_cancel _ _).symm
    obtain ⟨h₁, h₂⟩ := H.norm_apply_sub_hol_seg_le hG hr hω (κ := κ) (z := y)
      (by simpa [Bond.plus] using hb') (hz ▸ hb)
    have e : U.hol (seg κ false (up h m k j z) (2 * h + 1)) =
        (U.hol (seg κ true (up h m k j y) (2 * h + 1)))⁻¹ := by
      have := AverageHolo.hol_segZ_neg U κ (up h m k j y) ((2 * h + 1 : ℕ) : ℤ)
      have hs : up h m k j y + ((2 * h + 1 : ℕ) : ℤ) • unit _ κ = up h m k j z := by
        rw [hz, LevelsBridge.up_add h m k j hj, RetainedUnit.up_unit, natCast_zsmul]
      rwa [hs] at this
    refine ⟨h₁.inv, ?_⟩
    change ‖(((V κ y)⁻¹ : GLN) : Mat) - U.hol (seg κ false (up h m k j z) (2 * h + 1))‖ ≤ _
    rw [e, norm_inv_sub_inv_of_isU h₁ (hol_isU H.isGField.gauge _)]
    exact h₂
  · exact H.norm_apply_sub_hol_seg_le hG hr hω hb (by simpa [Bond.plus] using hb')

/-- **The average along a path of `X` against the fine path** (Supplement, the first step of the
proof of `eq:translated-transports`). -/
theorem norm_hol_sub_hol_finePath_le (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hj : j < k) (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ r) :
    ∀ γ : List (Bond Coarse), (∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) → IsU (V.hol γ) ∧
      ‖(V.hol γ : Mat) - U.hol (finePath γ)‖ ≤
        γ.length * (2 * Real.pi * Real.sqrt N * (2 * h + 1 : ℕ) ^ 2 * ω)
  | [], _ => ⟨by simpa using IsU.one, by simp [finePath]⟩
  | b :: γ, hγ => by
    obtain ⟨hb, hγ⟩ := List.forall_mem_cons.1 hγ
    obtain ⟨u₁, h₁⟩ := H.norm_val_sub_hol_seg_le hj hG hr hω hb.1 hb.2
    obtain ⟨u₂, h₂⟩ := norm_hol_sub_hol_finePath_le H hj hG hr hω γ hγ
    have e : U.hol (finePath (b :: γ)) =
        U.hol (seg b.dir b.pos (up h m k j b.site) (2 * h + 1)) * U.hol (finePath γ) :=
      hol_append _ _
    rw [LatticePaths.hol_cons, e, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact ⟨u₁.mul u₂, (norm_mul_sub_mul_le_of_isU u₁ (hol_isU H.isGField.gauge _)).trans
      ((add_le_add h₁ h₂).trans_eq (add_comm _ _))⟩

/-- A path stays within its length of its first point. -/
theorem dinf_le_length_of_chain {n : ℕ} [NeZero n] : ∀ (π : List (Bond n)) (y : Site n),
    Chain y π → (∀ t ∈ π, dinf t.site y ≤ π.length ∧ dinf t.plus y ≤ π.length) ∧
      dinf (endpt y π) y ≤ π.length
  | [], y, _ => by simp [endpt, dinf, cd_zero]
  | b :: π, y, ⟨hb, hπ⟩ => by
    subst hb
    obtain ⟨ih, he⟩ := dinf_le_length_of_chain π b.plus hπ
    have h₁ : dinf b.plus b.site ≤ 1 := by
      rw [dinf_comm]
      exact (dinf_le_d1 _ _).trans (d1_plus b)
    have h₀ : dinf b.site b.site = 0 := by simp [dinf, cd_zero]
    have ht (x) (hx : dinf x b.plus ≤ π.length) : dinf x b.site ≤ π.length + 1 :=
      (dinf_triangle _ _ _).trans (add_le_add hx h₁)
    refine ⟨fun t ht' ↦ ?_, ht _ he⟩
    rcases List.mem_cons.1 ht' with rfl | ht'
    · simp only [List.length_cons]
      omega
    · exact ⟨ht _ (ih t ht').1, ht _ (ih t ht').2⟩

/-- **The transports of a path and of its translate** (Supplement, `eq:translated-transports`).
Let `γ` be a shortest path of `T^{(j+1)}` from `y` to `y'` in `X`, and let `π` be a path of
`T^{(j)}` from `y` of at most `4L` bonds. With the translate `π'` of `π` by
`y' - y` and the translate `γ_z` of `[γ]` to the end `z` of `π`,
`‖V(γ) U(π') - U(π) U(γ_z)‖ ≤ |y - y'|₁ (2π + 4) √N L² ω`. -/
theorem norm_hol_mul_hol_sub_le (H : IsRegularAverage G U V X Y ω) [CompactSpace G.carrier]
    (hj : j < k) (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ r) {y y' : Site Coarse}
    {γ : List (Bond Coarse)} (hγ : IsShortest y y' γ) (hγX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X)
    {π : List (Bond Fine)} (hπ : Chain (up h m k j y) π) (hπL : π.length ≤ 4 * (2 * h + 1)) :
    ‖((V.hol γ * U.hol (π.map (Bond.shift · (up h m k j y' - up h m k j y))) : GLN) : Mat) -
        (U.hol π * U.hol ((finePath γ).map
          (Bond.shift · (endpt (up h m k j y) π - up h m k j y))) : GLN)‖ ≤
      d1 y y' * (translateConst N h * ω) := by
  have hU := H.isGField.gauge
  have hπY := (dinf_le_length_of_chain π _ hπ).1
  have hβ : 0 ≤ Real.sqrt N * ω := mul_nonneg (Real.sqrt_nonneg _) H.nonneg
  obtain ⟨hc, he⟩ := chain_finePath (h := h) hj γ y hγ.1
  rw [hγ.2.1] at he
  obtain ⟨u₁, h₁⟩ := H.norm_hol_sub_hol_finePath_le hj hG hr hω γ hγX
  -- the squares between the translates of `π` along `[γ]`
  have hmem {b : Bond Coarse} (hb : b ∈ γ) {i : ℕ} (hi : i ≤ 2 * h + 1) {p : Site Fine}
      (hp : dinf p (up h m k j y) ≤ π.length) :
      p + (up h m k j b.site + i • dvec b.dir b.pos - up h m k j y) ∈ (Y : Set (Site Fine)) := by
    refine H.collar b.site (hγX b hb).1 _ ((dinf_triangle _
      (up h m k j b.site + i • dvec b.dir b.pos) _).trans ?_)
    have e : dinf (p + (up h m k j b.site + i • dvec b.dir b.pos - up h m k j y))
        (up h m k j b.site + i • dvec b.dir b.pos) = dinf p (up h m k j y) := by
      simp only [dinf, Pi.add_apply, Pi.sub_apply]
      congr 1
      funext ν
      congr 1
      ring
    have := dinf_add_nsmul_dvec_le (up h m k j b.site) b.dir b.pos i
    omega
  have h₂ := norm_hol_mul_hol_shift_sub_le hU hβ H.plaqBound hπ (finePath γ) _ hc
      fun t ht t' ht' ↦ by
    obtain ⟨t₀, ht₀, rfl⟩ := mem_map_shift.1 ht'
    obtain ⟨b, hb, i, hi, hs, hp⟩ := exists_of_mem_finePath ht
    have hd (p : Site Fine) : p + (t.site - up h m k j y) + dvec t.dir t.pos =
        p + (t.plus - up h m k j y) := by
      rw [show t.plus = t.site + dvec t.dir t.pos from rung_plus t.site t.dir t.pos]
      abel
    rw [Bond.shift_plus, hd, show (t₀.shift (t.site - up h m k j y)).site =
      t₀.site + (t.site - up h m k j y) from rfl, hd, hs, hp]
    exact ⟨hmem hb hi.le (hπY t₀ ht₀).1, hmem hb hi.le (hπY t₀ ht₀).2, hmem hb hi (hπY t₀ ht₀).1,
      hmem hb hi (hπY t₀ ht₀).2⟩
  rw [sub_self, map_shift_zero, he, length_finePath] at h₂
  have h₃ := norm_mul_sub_mul_le_of_isU (a := V.hol γ) (a' := U.hol (finePath γ))
    (b := U.hol (π.map (Bond.shift · (up h m k j y' - up h m k j y))))
    (b' := U.hol (π.map (Bond.shift · (up h m k j y' - up h m k j y)))) u₁ (hol_isU hU _)
  rw [sub_self, norm_zero, add_zero] at h₃
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (h₃.trans h₁) h₂).trans ?_)
  rw [hγ.2.2, translateConst]
  have hl : (π.length : ℝ) * (Real.sqrt N * ω) ≤
      (4 * (2 * h + 1) : ℕ) * (Real.sqrt N * ω) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hπL) hβ
  have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg ((2 * h + 1) * d1 y y'))
  push_cast at this ⊢
  linarith

end IsRegularAverage

end MultiscaleAverages

end CoreLean
