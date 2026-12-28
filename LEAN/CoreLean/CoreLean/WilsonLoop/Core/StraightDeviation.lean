module

public import CoreLean.RetainedAxialStraight
public import CoreLean.WilsonLoop.Core.StraightAverages

@[expose] public section

/-!
# The averages of a field in the axial gauge and the straight extension of its top average

`cor:axial-straight` (Core, `BALABAN_CORE.tex`) compares the averages `M^i(U)`, `i < j`, of a field in the axial gauge on the two blocks of
a bond `c'` of `T^{(j)}` with the values `s(c)`: `1` on the bonds inside a block, and `M^j(U)(c')` on the bonds from the first block to
the second. These are the values of the averages of the straight extension of `M^j(U)` (`fieldAverage_straightExt`), the data of
`lem:localised-background`.

* `CubeGrid.cubeOf_img`, `CubeGrid.exists_img_of_cubeOf_eq`: the points of the box of the corollary and the cubes of a grid.
* `sval_eq_gridExt`: the value `s(c)` is the value of the straight extension relative to the grid.
* `exists_norm_Mpow_sub_gridExt_le`: the corollary with the straight extension in the place of `s`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open BoxGeometry AxialStraightLattice LevelsBridge MultiscaleAverages BlockPaths RetainedInteriorStraddling

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Grid

variable {n h i j : ℕ} [NeZero n] (g : CubeGrid n)

/-- The cube of a point of the box of the corollary, in the coordinates about the centre of the cube `c`. -/
theorem CubeGrid.cubeOf_img (hs : (g.side : ℤ) = Lz h ^ (j - i)) (hij : i ≤ j) (c : g.Idx) {v : Fin 4 → ℤ} (hv : Lat (Lz h) i v)
    (s : Fin 4 → ℤ) (hb : Blk (Lz h) j (Lz h ^ j • s) v) :
    g.cubeOf (img h (g.centre c) i v) = c + fun σ => ((s σ : ℤ) : ZMod g.num) := by
  funext σ
  have hA : 0 < Lz h ^ i := pow_pos (Lz_pos h) _
  have hAQ : Lz h ^ j = Lz h ^ i * g.side := by rw [hs, ← pow_add, Nat.add_sub_cancel' hij]
  have hq : v σ = Lz h ^ i * qt h i v σ := by
    have := congrFun (qt_spec hv) σ
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  set d := qt h i v σ - g.side * s σ with hd
  have hvd : v σ - (Lz h ^ j • s) σ = Lz h ^ i * d := by
    rw [Pi.smul_apply, smul_eq_mul, hq, hAQ, hd]; ring
  have h2 := hb σ
  rw [hvd, hAQ] at h2
  have hl : -(g.side : ℤ) < 2 * d := lt_of_mul_lt_mul_left (a := Lz h ^ i) (by linarith only [h2.1]) hA.le
  have hu : 2 * d < g.side := lt_of_mul_lt_mul_left (a := Lz h ^ i) (by linarith only [h2.2]) hA.le
  have hdn : d.natAbs ≤ (g.side - 1) / 2 := by
    obtain ⟨a, ha⟩ := g.odd_side
    omega
  have e : img h (g.centre c) i v σ = blockCtr g.side (c σ + ((s σ : ℤ) : ZMod g.num)) + (d : ZMod n) := by
    have hq' : qt h i v σ = d + g.side * s σ := by rw [hd]; ring
    show blockCtr g.side (c σ) + ((qt h i v σ : ℤ) : ZMod n) = _
    rw [blockCtr_add g.side_mul_num, blockCtr_eq_intCast g.side_mul_num (u := ((s σ : ℤ) : ZMod g.num)) rfl, hq']
    push_cast
    ring
  show blockIdx g.side g.num _ = _
  rw [e, blockIdx_blockCtr_add_intCast g.side_mul_num g.odd_side _ hdn]
  rfl

/-- The points of a cube of the grid in the coordinates about the centre of the cube `c`. -/
theorem CubeGrid.exists_img_of_cubeOf_eq (hs : (g.side : ℤ) = Lz h ^ (j - i)) (hij : i ≤ j) (c : g.Idx) (s : Fin 4 → ℤ) {x : Site n}
    (hx : g.cubeOf x = c + fun σ => ((s σ : ℤ) : ZMod g.num)) :
    ∃ v, Lat (Lz h) i v ∧ Blk (Lz h) j (Lz h ^ j • s) v ∧ x = img h (g.centre c) i v := by
  have hA : 0 < Lz h ^ i := pow_pos (Lz_pos h) _
  have hAQ : Lz h ^ j = Lz h ^ i * g.side := by rw [hs, ← pow_add, Nat.add_sub_cancel' hij]
  set t : Fin 4 → ℤ := fun σ => (x σ - blockCtr g.side (blockIdx g.side g.num (x σ))).valMinAbs with ht
  have htb : ∀ σ, (t σ).natAbs ≤ (g.side - 1) / 2 := fun σ => cd_sub_blockCtr_blockIdx_le g.side_mul_num g.odd_side (x σ)
  set q : Fin 4 → ℤ := fun σ => g.side * s σ + t σ with hq
  refine ⟨Lz h ^ i • q, fun σ => ⟨q σ, rfl⟩, fun σ => ?_, ?_⟩
  · have e : (Lz h ^ i • q) σ - (Lz h ^ j • s) σ = Lz h ^ i * t σ := by
      simp only [Pi.smul_apply, smul_eq_mul, hAQ, hq]; ring
    rw [e, hAQ]
    have h1 := htb σ
    obtain ⟨a, ha⟩ := g.odd_side
    have h2 : 2 * t σ ≤ g.side - 1 := by omega
    have h3 : -((g.side : ℤ) - 1) ≤ 2 * t σ := by omega
    have h4 : (1 : ℤ) ≤ Lz h ^ i := hA
    have h5 := mul_le_mul_of_nonneg_left h2 hA.le
    have h6 := mul_le_mul_of_nonneg_left h3 hA.le
    constructor
    · linarith only [h6, h4]
    · linarith only [h5, h4]
  · funext σ
    show x σ = blockCtr g.side (c σ) + ((qt h i (Lz h ^ i • q) σ : ℤ) : ZMod n)
    rw [qt_eq rfl]
    have h1 : blockIdx g.side g.num (x σ) = c σ + ((s σ : ℤ) : ZMod g.num) := congrFun hx σ
    have h2 : ((t σ : ℤ) : ZMod n) = x σ - blockCtr g.side (blockIdx g.side g.num (x σ)) := ZMod.coe_valMinAbs _
    rw [hq]
    push_cast
    rw [h2, h1, blockCtr_add g.side_mul_num, blockCtr_eq_intCast g.side_mul_num (u := ((s σ : ℤ) : ZMod g.num)) rfl]
    push_cast
    ring

end Grid

section Values

variable {G : GaugeGroup N} {n h i j : ℕ} [NeZero n] (g : CubeGrid n)

/-- The two blocks of the box are the cubes `c` and `c + e_μ`. -/
theorem CubeGrid.cubeOf_img_of_inB (hs : (g.side : ℤ) = Lz h ^ (j - i)) (hij : i ≤ j) (c : g.Idx) {μ : Fin 4} {v : Fin 4 → ℤ}
    (hv : Lat (Lz h) i v) : (Blk (Lz h) j 0 v → g.cubeOf (img h (g.centre c) i v) = c) ∧
      (Blk (Lz h) j (cp (Lz h) j μ) v → g.cubeOf (img h (g.centre c) i v) = c + unit _ μ) := by
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [g.cubeOf_img hs hij c hv 0 (by rwa [smul_zero])]
    funext σ
    simp
  · rw [g.cubeOf_img hs hij c hv (Pi.single μ 1) (by rwa [← ev_eq_smul])]
    congr 1
    funext σ
    by_cases hσ : σ = μ
    · subst hσ; simp [unit]
    · simp [unit, Pi.single_eq_of_ne hσ]

/-- **The value `s(c)` of the corollary is the value of the straight extension** relative to the grid of the blocks. -/
theorem sval_eq_gridExt (hs : (g.side : ℤ) = Lz h ^ (j - i)) (hij : i ≤ j) (h3 : 3 ≤ g.num) (c : g.Idx) (μ : Fin 4)
    (V : GField G g.num) (a : Bd (Lz h) j μ i) :
    sval (Lz h) j μ (1 : GLN) (V μ c : GLN) i a = (gridExt g V a.val.2 (img h (g.centre c) i a.val.1) : GLN) := by
  haveI : Fact (1 < g.num) := ⟨by omega⟩
  obtain ⟨⟨v, ν⟩, hv, hb, hb'⟩ := a
  have hv' : Lat (Lz h) i (v + ev (Lz h) i ν) := lat_add (Lz_odd h) (Lz_one h) hv (ev_lat (Lz_odd h) (Lz_one h) i ν)
  have hx' : img h (g.centre c) i v + unit n ν = img h (g.centre c) i (v + ev (Lz h) i ν) := by
    rw [ev_eq_smul]; exact RegularAverages.img_unit _ hv ν
  have hne : c + unit g.num μ ≠ c := fun he => by
    have := congrFun he μ
    simp [unit] at this
  have key := g.cubeOf_img_of_inB hs hij c (μ := μ) hv
  have key' := g.cubeOf_img_of_inB hs hij c (μ := μ) hv'
  have hstep := g.cubeOf_add_unit (img h (g.centre c) i v) ν
  rw [hx'] at hstep
  unfold sval gridExt
  simp only
  rw [hx']
  have hexcl : ∀ w, Blk (Lz h) j (cp (Lz h) j μ) w → ¬ side (Lz h) j w := fun w hw hw' => excl (Lz_odd h) (Lz_one h) hw' hw
  rcases hb with hb | hb <;> rcases hb' with hb' | hb'
  · rw [ite_eq_left (show side (Lz h) j v ↔ side (Lz h) j (v + ev (Lz h) i ν) from iff_of_true hb hb'), ite_eq_left ((key.1 hb).trans (key'.1 hb').symm)]
    rfl
  · rw [ite_eq_right (show ¬(side (Lz h) j v ↔ side (Lz h) j (v + ev (Lz h) i ν)) from fun he => hexcl _ hb' (he.1 hb)), ite_eq_right fun he => hne (((key'.2 hb').symm.trans he.symm).trans (key.1 hb)),
      key.1 hb]
    rw [key.1 hb, key'.2 hb'] at hstep
    have hν : μ = ν := by
      by_contra hμν
      have := congrFun (hstep.resolve_left hne) μ
      simp [unit, Pi.single_eq_of_ne hμν] at this
    rw [hν]
  · exfalso
    rw [key.2 hb, key'.1 hb'] at hstep
    have := congrFun (hstep.resolve_left (Ne.symm hne)) μ
    simp only [Pi.add_apply, unit, Pi.single_eq_same, add_assoc] at this
    have h0 := left_eq_add.1 this
    by_cases hμν : μ = ν
    · subst hμν
      rw [Pi.single_eq_same] at h0
      have h2 : ((2 : ℕ) : ZMod g.num) = 0 := by rw [← h0]; norm_num
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h2)
      omega
    · rw [Pi.single_eq_of_ne hμν, add_zero] at h0
      exact one_ne_zero h0
  · rw [ite_eq_left (show side (Lz h) j v ↔ side (Lz h) j (v + ev (Lz h) i ν) from iff_of_false (hexcl _ hb) (hexcl _ hb')), ite_eq_left ((key.2 hb).trans (key'.2 hb').symm)]
    rfl

end Values

/-- **`cor:axial-straight` with the straight extension**: let the field `U` be in the axial gauge of the mean transports on the box of the
bond `(μ, c)` of `T^{(j)}`, with plaquettes at most `α` in the units of the level `j`. Then the average of the order `i < j` differs on the
bonds of the two blocks by at most `C_s α` from the straight extension of every field with the value `M^j(U)(μ, c)` at the bond. -/
theorem exists_norm_Mpow_sub_gridExt_le [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ (m k j : ℕ), 1 ≤ m → 1 ≤ j → j ≤ k → ∀ (μ : Fin 4) (z : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (α : ℝ),
      0 ≤ α → α ≤ cs → LocalGaugeField G (Reg h j μ 0 (baseOf h m k z j 0)) U →
      BlockHolonomies.PlaqBoundHS U (Reg h j μ 0 (baseOf h m k z j 0)) (α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ j) →
      (∀ i < j, ∀ y ∈ Reg h j μ (i + 1) (baseOf h m k z j (i + 1)), ∀ x : Pts h,
        RelativeAverage.trans (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U i) (up h m k i y) h x = 1) →
      ∀ i < j, ∀ (g : CubeGrid (nn h m k i)), (g.side : ℤ) = Lz h ^ (j - i) → ∀ (c : g.Idx), (∀ σ, ((z σ : ℤ) : ZMod g.num) = c σ) →
      ∀ (V : GField G g.num),
        (V μ c : GLN) = Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j μ (baseOf h m k z j j) →
      ∀ ν x, (g.cubeOf x = c ∨ g.cubeOf x = c + unit _ μ) →
        (g.cubeOf (x + unit _ ν) = c ∨ g.cubeOf (x + unit _ ν) = c + unit _ μ) →
        ‖(Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U i ν x : Mat) - (gridExt g V ν x : GLN)‖ ≤
          max 1 (4 * (59 * Real.sqrt N)) * α := by
  obtain ⟨cs, hcs, H⟩ := RetainedAxialStraight.retained_axial_straight_all_bonds G hGc h hh
  refine ⟨cs, hcs, ?_⟩
  intro m k j hm hj hjk μ z U α hα hαc hU hP hAx i hi g hs c hz V hV ν x hx hx'
  have hbase : baseOf h m k z j i = g.centre c := funext fun σ => by
    show ((Lz h ^ (j - i) * z σ : ℤ) : ZMod (nn h m k i)) = blockCtr g.side (c σ)
    rw [blockCtr_eq_intCast g.side_mul_num (hz σ), hs]
  have h3 : 3 ≤ g.num := by
    have h1 := RetainedAxialStraight.large_torus h m k j hm hjk hh hi
    rw [← hs] at h1
    have h2 : (g.side : ℤ) * g.num = nn h m k i := by exact_mod_cast g.side_mul_num
    have h4 : 0 < (g.side : ℤ) := by rw [hs]; exact pow_pos (Lz_pos h) _
    rw [← h2, mul_comm] at h1
    exact_mod_cast le_of_mul_le_mul_left h1 h4
  have hmem : ∀ y, (g.cubeOf y = c ∨ g.cubeOf y = c + unit _ μ) → y ∈ Reg h j μ i (baseOf h m k z j i) := by
    rintro y (hy | hy)
    · obtain ⟨v, h1, h2, h4⟩ := g.exists_img_of_cubeOf_eq hs hi.le c 0 (x := y) (by rw [hy]; funext σ; simp)
      exact ⟨v, h1, Or.inl (by rwa [smul_zero] at h2), by rw [hbase]; exact h4⟩
    · obtain ⟨v, h1, h2, h4⟩ := g.exists_img_of_cubeOf_eq hs hi.le c (Pi.single μ 1) (x := y) (by
        rw [hy]
        congr 1
        funext σ
        by_cases hσ : σ = μ
        · subst hσ; simp [unit]
        · simp [unit, Pi.single_eq_of_ne hσ])
      exact ⟨v, h1, Or.inr (by rwa [← ev_eq_smul] at h2), by rw [hbase]; exact h4⟩
  obtain ⟨a, he, hN⟩ := H m k j hm hj hjk μ z U .mean α hα hαc hU hP (fun l hl w hw hb y => by
    have h1 := hAx l hl _ ⟨w, hw, hb, rfl⟩ y
    rwa [up_img h m k (baseOf h m k z j) l (hl.trans_le hjk) (base_up h m k z j l hl (hl.trans_le hjk)) w hw] at h1)
    i hi ⟨x, ν, true⟩ (hmem x hx) (hmem _ hx')
  have h1 := congrArg Bond.site he
  have h2 := congrArg Bond.dir he
  change x = img h (baseOf h m k z j i) i a.val.1 at h1
  change ν = a.val.2 at h2
  rw [h1, h2, hbase, ← sval_eq_gridExt g hs hi.le h3 c μ V a, hV, ← hbase, ← h1, ← h2]
  exact hN

end CoreLean.WilsonLoop
