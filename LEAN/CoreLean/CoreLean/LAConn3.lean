module

public import CoreLean.LAGoodCubes
public import CoreLean.LAConstituents
public import CoreLean.LAConn2

@[expose] public section

/-! # The centres `□̂₀`, `X̂'`, and `X̂` are wall-connected

`def:constituents`: the centres of the constituents are `X̂` for a term `(j, X, z)`, `X̂'` for an action term `(j, z)`
with the cube `X'` of the radius `a_j + a₀` about `z`, and `□̂₀` for a good cube with `□₀ = □^{∼5}`. Each is
wall-connected (`LAConn2`):

* `hat_cube0_wconn`: `□₀` is the closed cube of side `12Ma_m` about the corner (`cube0_eq_cell`), a closed ball;
* `hat_actCube_wconn`: the sites of `X'` are those within the `ℓ^∞`-distance `(L^j + 1)a₀` of `z` (`dist_ef_eq`);
* `hat_domain_wconn`: for `X ∈ 𝐃_j`, `j ⩽ n`, the centres of the cubes of `X` are joined by walls, each site of `X`
  lies in the cube of `π_n` containing the cube of `π_j` of `X` about it (`cell_sub_cell_of_mem`, `L` odd), and two
  centres of `π_j` which share a wall lie in one cube of `π_n` or in two which share a wall (`parC_step`); for `j = n`
  the cubes of `X̂` are those of `X` (`parC_self`). -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies

section Inst

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- `2a₀ ⩽ Ma_n`. -/
lemma two_sp0_le (hM2 : 2 ≤ S.L ^ S.mM) : 2 * sp (TT).L (TT).k 0 ≤ piSide (S := TT) S.mM n := by
  rw [piSide_eq]
  have h0 : sp (TT).L (TT).k 0 = eta (TT).L (TT).k := by simp [sp]
  have hL : 2 ≤ (TT).L ^ (S.mM + n) := hM2.trans (Nat.pow_le_pow_right (TT).Lpos (Nat.le_add_right _ _))
  have hL' : (2 : ℝ) ≤ (((TT).L ^ (S.mM + n) : ℕ) : ℝ) := by exact_mod_cast hL
  rw [h0]
  exact mul_le_mul_of_nonneg_right hL' (h0 ▸ sp0_pos (TT)).le

/-- **`□̂₀` is wall-connected.** -/
theorem hat_cube0_wconn (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hM2 : 2 ≤ S.L ^ S.mM) {m : ℕ} (hm : m ≤ S.k)
    (k : Fin 4 → Fin (StepCubes.stepQ S m)) :
    WConn (piSide (S := TT) S.mM n)
      ((hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k) : Finset _) : Set (Tor (ellT (TT).L (TT).mT))) := by
  have hs := StepCubes.stepSide_pos S m
  refine hatCells_ball_wconn S n mw hmw' hC hmn (two_sp0_le S n mw hmw' hC hM2) _
    (fun ν => StepCubes.stepSide S m * (((k ν : ℕ) : ℝ) + 1 / 2)) (R := 6 * StepCubes.stepSide S m)
    (by positivity) fun x => ?_
  show (TT).ef x ∈ RetainedSmallField.cube0 S m k ↔ _
  rw [RetainedSmallField.cube0_eq_cell S hm k]
  show dist ((TT).ef x) (RetainedSmallField.cornerPt S m k) ≤ 2 * (6 * StepCubes.stepSide S m) / 2 ↔
    dist ((TT).ef x) (RetainedSmallField.cornerPt S m k) ≤ 6 * StepCubes.stepSide S m
  constructor <;> intro h <;> linarith only [h]

/-- **`X̂'` is wall-connected.** -/
theorem hat_actCube_wconn (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hM2 : 2 ≤ S.L ^ S.mM) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) :
    WConn (piSide (S := TT) S.mM n)
      ((hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) : Finset _) :
        Set (Tor (ellT (TT).L (TT).mT))) := by
  have ha := SequenceAverages.a0_pos S
  refine hatCells_ball_wconn S n mw hmw' hC hmn (two_sp0_le S n mw hmw' hC hM2) _
    (fun ν => ((z ν).val : ℝ) * eta S.L S.k) (R := ((S.L ^ j + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)
    (by positivity) fun x => ?_
  have hd : ∀ y : Site (SequenceAverages.N0 S), dist (S.ef y) (S.ef z) ≤ ((S.L ^ j + 1 : ℕ) : ℝ) *
      SequenceAverages.a0 S ↔ y ∈ DirectAction.cubeX S.L j z := fun y => by
    rw [WalkFamilies.dist_ef_eq (S := S), mul_le_mul_iff_left₀ ha, Nat.cast_le]
    unfold Blocks.dinf DirectAction.cubeX
    rw [Finset.sup_le_iff]
    simp
  show S.ef x ∈ S.ef '' DirectAction.cubeX S.L j z ↔ dist (S.ef x) (S.ef z) ≤ _
  constructor
  · rintro ⟨y, hy, e⟩
    rw [← e]; exact (hd y).2 hy
  · intro h
    exact ⟨x, (hd x).1 h, rfl⟩

/-- **`X̂` is wall-connected** for a domain `X ∈ 𝐃_j`, `j ⩽ n`. -/
theorem hat_domain_wconn (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hL2 : 2 ≤ S.L) {j : ℕ} (hjn : j ≤ n)
    {X : Set (Tor (ellT S.L S.mT))} (hX : RetainedSmallField.IsLocDomain S j X) :
    WConn (piSide (S := TT) S.mM n)
      ((hatCells S n mw hmw' hC hmn X : Finset _) : Set (Tor (ellT (TT).L (TT).mT))) := by
  obtain ⟨Cs, hCs, hXC, hch⟩ := hX
  have hCs' : Cs ⊆ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM j) := hCs
  have hXC' : X = ⋃ c ∈ Cs, cell (piSide (S := TT) S.mM j) c := hXC
  have hsj := piSide_pos (S := TT) S.mM j
  have hsite : ∀ d ∈ Cs, ∃ x : Site (SequenceAverages.N0 (TT)), (TT).ef x = d := fun d hd =>
    exists_ef_of_lat (TT) (lat_piSide_sub (TT) S.mM j (hCs' hd))
  have hDs : ∀ d ∈ Cs, ∃ x : Site (SequenceAverages.N0 (TT)), (TT).ef x = d ∧ d ∈ X := fun d hd => by
    obtain ⟨x, hx⟩ := hsite d hd
    refine ⟨x, hx, ?_⟩
    rw [hXC']
    exact mem_iUnion₂.2 ⟨d, hd, by rw [mem_cell, sub_self, norm_zero]; positivity⟩
  have hconn : WConn (piSide (S := TT) S.mM j) Cs := fun u hu v hv => by
    have h := hch u hu v hv
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact (ih hab.1).tail ⟨hab.1, hab.2.1, hab.2.2⟩
  rcases eq_or_lt_of_le hjn with hjn' | hlt
  · have e : n = j := hjn'.symm
    subst e
    have hself : ∀ c ∈ Cs, parC (TT) S.mM n c = c := fun c hc => parC_self hmn (hCs' hc)
    refine hatCells_wconn S n mw hmw' hC hmn X Cs (δ := piSide (S := TT) S.mM n) hDs (fun x hx => ?_)
      (fun u v huv => Or.inr ?_) hconn
    · rw [hXC'] at hx
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
      exact ⟨c, hc, by rwa [hself c hc]⟩
    · rw [hself u huv.1, hself v huv.2.1]
      exact ⟨⟨u, huv.1, hself u huv.1⟩, ⟨v, huv.2.1, hself v huv.2.1⟩, huv.2.2⟩
  · have hPn : piSide (S := TT) S.mM n = (((TT).L ^ (n - j) : ℕ) : ℝ) * piSide (S := TT) S.mM j := by
      rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
      have e : S.mM + n = (n - j) + (S.mM + j) := by omega
      rw [e, pow_add]
      push_cast
      ring
    have hmj : S.mM + j ≤ (TT).mT + (TT).k := by omega
    have hp : ellT (TT).L (TT).mT = ((2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + j)) : ℕ) : ℝ) *
        piSide (S := TT) S.mM j := by
      rw [← GridMaps.gridSide_eq_piSide (S := TT)]
      exact RetainedSmallField.ellT_eq_gridSide (TT) hmj
    have hM : 0 < 2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + j)) := by have := (TT).Lpos; positivity
    have hodd : Odd ((TT).L ^ (n - j)) := (TT).L_odd.pow
    have h2j : 2 * piSide (S := TT) S.mM j ≤ piSide (S := TT) S.mM n := by
      rw [hPn]
      have hL : 2 ≤ (TT).L ^ (n - j) :=
        hL2.trans ((pow_one (TT).L).symm.le.trans (Nat.pow_le_pow_right (TT).Lpos (by omega)))
      have hL' : (2 : ℝ) ≤ (((TT).L ^ (n - j) : ℕ) : ℝ) := by exact_mod_cast hL
      exact mul_le_mul_of_nonneg_right hL' hsj.le
    refine hatCells_wconn S n mw hmw' hC hmn X Cs (δ := piSide (S := TT) S.mM j) hDs (fun x hx => ?_)
      (parC_stepIn hmn hsite hsj.le h2j) hconn
    rw [hXC'] at hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    have hc₁ : parC (TT) S.mM n c ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM j) :=
      lat_subset hPn (parC_lat (TT) S.mM n c)
    have hmem := parC_mem (TT) S.mM n c
    refine ⟨c, hc, ?_⟩
    have hsub : cell (piSide (S := TT) S.mM j) c ⊆ cell (piSide (S := TT) S.mM n) (parC (TT) S.mM n c) := by
      rw [hPn] at hmem ⊢
      exact GridMaps.cell_sub_cell_of_mem hsj hM hp hodd (hCs' hc) hc₁ hmem
    exact hsub hxc

end Inst

end RetainedUnit
end CoreLean
