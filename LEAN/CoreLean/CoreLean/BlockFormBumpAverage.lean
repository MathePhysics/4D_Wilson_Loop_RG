module

public import CoreLean.BlockFormLayerBump

@[expose] public section

/-! The exact same-scale average of a concrete layer bump at the trivial
connection. The cyclic average is evaluated at the initial endpoint of the
layer bond even when the bump is centred at its terminal endpoint. -/

open Set

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds

variable (S : SeqDom) {N : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private def coarseEmb (j : ℕ) (w : TorusFourier.Tor (Kj S j)) : Fine :=
  tr (S := S) j (MomentumTorus.emb (rj S j) (Kj S j) w)

private lemma coarseEmb_injective {j : ℕ} (hj : j ≤ S.k) :
    Function.Injective (coarseEmb S j) := by
  intro x y he
  funext i
  have h := congrFun he i
  simp only [coarseEmb, tr_emb hj] at h
  have hn : 0 < S.L ^ j := pow_pos S.Lpos _
  have hlt (a : ZMod (Kj S j)) : S.L ^ j * a.val < SequenceAverages.N0 S := by
    rw [← L_pow_mul_K (S := S) hj]
    exact Nat.mul_lt_mul_of_pos_left a.val_lt hn
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _), Nat.mod_eq_of_lt (hlt _)] at h
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hn h)

private lemma coarseEmb_add {j : ℕ} (hj : j ≤ S.k)
    (x y : TorusFourier.Tor (Kj S j)) :
    coarseEmb S j (x + y) = coarseEmb S j x + coarseEmb S j y := by
  have hmod (t : ℕ) :
      ((S.L ^ j * (t % Kj S j) : ℕ) : ZMod (SequenceAverages.N0 S)) =
      ((S.L ^ j * t : ℕ) : ZMod (SequenceAverages.N0 S)) := by
    rw [← L_pow_mul_K (S := S) hj]
    exact LevelsBridge.cast_mul_mod _ _ _
  funext i
  simp only [coarseEmb, tr_emb hj, Pi.add_apply, ZMod.val_add]
  rw [hmod, Nat.mul_add, Nat.cast_add]

private lemma coarseEmb_unit {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) :
    coarseEmb S j (Pi.single μ 1) = ((S.L ^ j : ℕ) : ZMod (SequenceAverages.N0 S)) • unit _ μ := by
  have : Fact (1 < Kj S j) := ⟨Nat.lt_of_succ_le (coarseSize_ge S j)⟩
  funext i
  simp only [coarseEmb, tr_emb hj, unit, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = μ
  · subst hi
    simp [ZMod.val_one]
  · simp [Pi.single_eq_of_ne hi]

noncomputable def initialFine (c : LBond S) : Fine := crd S 0 c.1.2.1

lemma ef_initialFine (c : LBond S) : S.ef (initialFine S c) = c.1.2.1 :=
  ef_crd0 S (T_zero_of_mem S c.property.2.1)

lemma initialFine_inLat (c : LBond S) : Blocks.InLat S.L c.scale (initialFine S c) := by
  apply (inLat_iff S.Lpos (N0_eq S) _).2
  change S.ef (initialFine S c) ∈ S.TL c.scale
  rw [ef_initialFine]
  exact c.property.2.1

private lemma layer_bond_eq {c d : LBond S} (hs : d.scale = c.scale) :
    (d.1.2.2 = c.1.2.2 ∧ initialFine S d = initialFine S c) ↔ d = c := by
  constructor
  · rintro ⟨hi, hz⟩
    have hy := congrArg S.ef hz
    rw [ef_initialFine, ef_initialFine] at hy
    exact Subtype.ext (Prod.ext hs (Prod.ext hy hi))
  · rintro rfl
    exact ⟨rfl, rfl⟩

private lemma coarse_initial (c : LBond S) :
    BumpField.cminus (Kj S c.scale) c.1.2.2 (fromTerminal S c)
        (cr c.scale (crd S 0 (center S c))) = cr c.scale (initialFine S c) := by
  classical
  by_cases h : c.1.2.1 ∈ S.Ω c.scale
  · simp [BumpField.cminus, fromTerminal, center, h, initialFine]
  · have hj : c.scale ≤ S.k := c.property.1
    have hstep : cr c.scale (crd S 0 (center S c)) =
        cr c.scale (initialFine S c) + Pi.single c.1.2.2 1 := by
      apply coarseEmb_injective S hj
      rw [coarseEmb_add S hj, coarseEmb_unit S hj]
      change tr (S := S) c.scale
          (MomentumTorus.emb (rj S c.scale) (Kj S c.scale)
            (cr c.scale (crd S 0 (center S c)))) =
        tr (S := S) c.scale (MomentumTorus.emb (rj S c.scale) (Kj S c.scale)
          (cr c.scale (initialFine S c))) + _
      rw [tr_emb_cr S hj (center_fine_inLat S c), tr_emb_cr S hj (initialFine_inLat S c)]
      apply emb_injective S.Lpos (N0_eq S)
      change S.ef (crd S 0 (center S c)) = S.ef (initialFine S c + _)
      rw [ef_crd0 S (T_zero_of_mem S (center_mem_lattice S c)), ef_add,
        ef_initialFine, ef_smul_unit]
      simp [center, h, SeqDom.bend, sp, Nat.cast_pow]
    simp [BumpField.cminus, fromTerminal, h, hstep]

/-- The cyclic scalar average, read in the fine lattice coordinates. -/
private lemma QtS_coarseEmb {j : ℕ} (hj : j ≤ S.k) (A : Fin 4 → Fine → ℂ) (μ : Fin 4)
    (y : TorusFourier.Tor (Kj S j)) :
    MomentumTorus.Qop (rj S j) (Kj S j) (fun ρ x => A ρ (tr (S := S) j x)) μ y =
      QtS A j (coarseEmb S j y) μ := by
  unfold MomentumTorus.Qop QtS coarseEmb
  rw [sum_Blk_tr hj y]
  simp only [tr_add hj, tr_single hj, Finset.mul_sum]
  have hn : 2 * rj S j + 1 = S.L ^ j := n_eq S j
  rw [← hn]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
  ring

private lemma Qseq_one_Qt (A : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) RelativeAverage.oneC A c =
      Qt S A c.scale (initialFine S c) c.1.2.2 := by
  have hj : c.scale ≤ S.k := c.property.1
  have hl := initialFine_inLat S c
  have hc := crd_ef S (j := c.scale) hj hl
  rw [ef_initialFine] at hc
  rw [Qseq_apply]
  change MultiscaleAverages.Qcomp (hS S) S.mT S.k (fun _ => True)
    (fun W => LogM (W : Mat)) RelativeAverage.oneC c.scale A c.1.2.2
      (crd S c.scale c.1.2.1) = _
  rw [hc]
  exact qcomp_one_Qt S hj hl _ _

open scoped Classical in
/-- The average of a single concrete multiscale bump at the trivial connection
is exactly its original layer datum at its own bond, and zero at every other
bond of that scale. -/
theorem coefficient_average_same_scale (c d : LBond S) (hscale : d.scale = c.scale) (Z : Mat) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) RelativeAverage.oneC
      (fun i x => (coefficient S c i x : ℂ) • Z) d = if d = c then Z else 0 := by
  classical
  have heq := layer_bond_eq S hscale
  by_cases hj : c.scale = 0
  · rw [Qseq_scale_zero _ _ _ _ _ _ (hscale.trans hj)]
    by_cases he : d = c
    · subst d
      simp [coefficient, hj]
    · have hf : ¬(d.1.2.2 = c.1.2.2 ∧ crd S 0 d.1.2.1 = crd S 0 c.1.2.1) :=
        fun h => he (heq.mp h)
      simp [coefficient, hj, he, hf]
  ext a b
  have hc := Qseq_one_Qt S (fun i x => (coefficient S c i x : ℂ) • Z) d
  rw [hscale] at hc
  rw [hc, Qt_entry]
  let A : Fin 4 → Fine → ℂ := fun i x => ((coefficient S c i x : ℂ) • Z) a b
  let w := cr c.scale (initialFine S d)
  have hlat : Blocks.InLat S.L c.scale (initialFine S d) := hscale ▸ initialFine_inLat S d
  have htr : coarseEmb S c.scale w = initialFine S d :=
    tr_emb_cr S (j := c.scale) c.property.1 hlat
  have hQ := QtS_coarseEmb S (j := c.scale) c.property.1 A d.1.2.2 w
  rw [htr] at hQ
  change QtS A c.scale (initialFine S d) d.1.2.2 = _
  rw [← hQ]
  let y := cr c.scale (crd S 0 (center S c))
  have hinput : (fun ρ x => A ρ (tr (S := S) c.scale x)) =
      (fun ρ x => (BumpField.phiR (rj S c.scale) (Kj S c.scale) c.1.2.2
        (fromTerminal S c) y ρ x : ℂ) * Z a b) := by
    funext ρ x
    simp only [A, coefficient, ite_eq_right hj, trinv_tr (j := c.scale) c.property.1,
      Matrix.smul_apply, smul_eq_mul, y]
  rw [hinput, BumpField.bump_average _ _ (radius_pos S (Nat.pos_of_ne_zero hj)),
    coarse_initial S c]
  have hcoarse : (d.1.2.2 = c.1.2.2 ∧ w = cr c.scale (initialFine S c)) ↔ d = c := by
    constructor
    · rintro ⟨hi, hw⟩
      apply heq.mp
      have ht := congrArg (coarseEmb S c.scale) hw
      rw [htr] at ht
      have ht' : coarseEmb S c.scale (cr c.scale (initialFine S c)) = initialFine S c :=
        tr_emb_cr S (j := c.scale) c.property.1 (initialFine_inLat S c)
      rw [ht'] at ht
      exact ⟨hi, ht⟩
    · rintro rfl
      exact ⟨rfl, rfl⟩
  by_cases h : d = c
  · rw [ite_eq_left h, ite_eq_left (hcoarse.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hcoarse.mp hh))]
    rfl

end LayerBump
end BlockFormDirichlet
end CoreLean

