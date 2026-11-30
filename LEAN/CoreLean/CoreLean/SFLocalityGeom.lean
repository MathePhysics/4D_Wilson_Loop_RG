/-
The cones of the averages lie in a wide Dirichlet domain (BALABAN_CORE.tex, `lem:wide-domain`(ii) and the paragraph
after it): for a point of `𝐁` and a positive bond of a layer of the scale `j ≥ 1`, the bonds of `T^{(0)}` of the cone
of `Q'_j`, `Q_j` have both ends in `Ω_D`. The region of the cone is that of the cone conditions of the covariance
(`Rg`, `rg_box`); its sites have the scale `≥ j - 1` (`detB_region_scale`, `region_scale`), so for `j ≥ 2` they lie in
`Ω_1 ⊂ Ω_D`, and for `j = 1` they lie within `2L` of the point (or `3L` of the end of the bond in `Ω_1`), hence in a
wide `Ω_D`.

* `PD`, `memD_detB`, `memD_QB`;
* `coneB_QB`, `coneP_detB`.
-/
import CoreLean.SFLocality
import CoreLean.SFAssemblyLoc

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  MultiscaleAverages AverageHolo RelativeAverage LatticePaths
  RegularAverages BlockPaths AxialStraightLattice AxialReference SFLocality

variable (S : SeqDom) {N : ℕ}

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- The bonds of `T^{(0)}` with both ends in `Ω_D`. -/
def PD (ΩD : Set (Site (SequenceAverages.N0 S))) : Fin 4 → Site (SequenceAverages.N0 S) → Prop :=
  fun ν z => z ∈ ΩD ∧ z + unit _ ν ∈ ΩD

lemma cast_add_single (y : Site NF) (x : Fin 4 → ℤ) (ρ : Fin 4) :
    (y + fun σ => ((((x + Lz (SequenceAverages.hS S) ^ 0 • Pi.single ρ 1 : Fin 4 → ℤ)) σ : ℤ) : ZMod NF)) =
      (y + fun σ => ((x σ : ℤ) : ZMod NF)) + CoreLean.unit NF ρ := by
  funext σ
  simp only [pow_zero, one_smul, Pi.add_apply, CoreLean.unit]
  by_cases hσ : σ = ρ
  · subst hσ; simp; ring
  · simp [Pi.single_eq_of_ne hσ]

lemma dinf_cast_le (y : Site NF) (x : Fin 4 → ℤ) (B : ℕ) (hx : ∀ σ, (x σ).natAbs ≤ B) :
    dinf (y + fun σ => ((x σ : ℤ) : ZMod NF)) y ≤ B :=
  Finset.sup_le fun σ _ => by
    simp only [Pi.add_apply, add_sub_cancel_left]
    exact (cd_intCast_le _).trans (hx σ)

lemma inR_one_bound {μ : Fin 4} {x : Fin 4 → ℤ} (hx : RegularAverages.InR (SequenceAverages.hS S) 1 μ μ 0 x) :
    ∀ σ, (x σ).natAbs ≤ 2 * S.L := fun σ => by
  have h := hx σ
  have hL := Lz_hS S
  simp only [Hw, pow_one, pow_zero, hL] at h
  have hL3 : (3 : ℤ) ≤ S.L := by exact_mod_cast S.three_le_L
  split_ifs at h <;> omega

/-- **The sites of the region of a point of `𝐁` of the scale `j ≥ 1` lie in a wide `Ω_D`.** -/
theorem memD_detB (hRM : 2 * (S.L : ℝ) ≤ RMS) {ΩD : Set (Site NF)} (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD)
    (hW : WideDom S ΩD) {y : Site NF} (hy : y ∈ detB S.toDomSeq) (hj : 1 ≤ jj y) {μ : Fin 4} (x : Fin 4 → ℤ)
    (hx : RelativeAverage.Rg (SequenceAverages.hS S) (jj y) μ 0 x) :
    (y + fun σ => ((x σ : ℤ) : ZMod NF)) ∈ ΩD := by
  rcases Nat.lt_or_ge (jj y) 2 with h1 | h2
  · have hj1 : jj y = 1 := by omega
    have hy1 : S.ef y ∈ S.Ω 1 := by have := (detB_facts S hy).2.2.2.1; rwa [hj1] at this
    have hx1 : RegularAverages.InR (SequenceAverages.hS S) 1 μ μ 0 x := by
      have := hx; rw [hj1] at this; exact this
    exact hW _ y hy1 ((dinf_cast_le S y x (2 * S.L) (inR_one_bound S hx1)).trans (by omega))
  · have := detB_region_scale S hRM hy x hx
    exact hD _ (S.mem_toDomSeq_Ω.1 ((S.toDomSeq).Ω_anti (by omega) ((S.toDomSeq).mem_sc _)))

/-- **The sites of the region of a positive bond of a layer of the scale `j ≥ 1` lie in a wide `Ω_D`.** -/
theorem memD_QB (hRM : 2 * (S.L : ℝ) ≤ RMS) {ΩD : Set (Site NF)} (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD)
    (hW : WideDom S ΩD) {j : ℕ} {y : Site NF} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S) (hj : 1 ≤ j) (x : Fin 4 → ℤ)
    (hx : RegularAverages.InR (SequenceAverages.hS S) j μ μ 0 x) :
    (y + fun σ => ((x σ : ℤ) : ZMod NF)) ∈ ΩD := by
  rcases Nat.lt_or_ge j 2 with h1 | h2
  · have hj1 : j = 1 := by omega
    subst hj1
    have hq' := hq
    simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
    obtain ⟨-, -, -, hend, -⟩ := hq'
    have hdx := dinf_cast_le S y x (2 * S.L) (inR_one_bound S hx)
    rcases hend with hy1 | hy1
    · exact hW _ y hy1 (hdx.trans (by omega))
    · set y' := ynext S 1 y μ
      have hy'1 : S.ef y' ∈ S.Ω 1 := by
        rw [ef_ynext]; exact hy1
      have hyy : dinf y y' ≤ S.L := by
        rw [dinf_comm]
        refine Finset.sup_le fun σ _ => ?_
        simp only [y', ynext, pow_one, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, CoreLean.unit, smul_eq_mul]
        by_cases hσ : σ = μ
        · subst hσ; simp only [Pi.single_eq_same, mul_one]
          simpa using cd_intCast_le (N := SequenceAverages.N0 S) ((S.L : ℕ) : ℤ)
        · simp [Pi.single_eq_of_ne hσ, cd_zero]
      exact hW _ y' hy'1 ((dinf_triangle _ y y').trans (by omega))
  · have := region_scale S hRM hq x hx
    exact hD _ (S.mem_toDomSeq_Ω.1 ((S.toDomSeq).Ω_anti (by omega) ((S.toDomSeq).mem_sc _)))

set_option maxHeartbeats 3200000 in
/-- **The cone of a positive bond of a layer of the scale `j ≥ 1` lies in a wide `Ω_D`.** -/
theorem coneB_QB (hRM : 2 * (S.L : ℝ) ≤ RMS)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    {ΩD : Set (Site NF)} (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD) (hW : WideDom S ΩD)
    {j : ℕ} {y : Site NF} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S) (hj : 1 ≤ j) :
    ConeB (SequenceAverages.hS S) S.mT S.k (PD S ΩD) j μ (SequenceAverages.crd S j (S.ef y)) := by
  classical
  have hq' := hq
  simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
  obtain ⟨hjk1, hlat, -⟩ := hq'
  have hjk : j ≤ S.k := Nat.lt_succ_iff.1 hjk1.1
  set h := SequenceAverages.hS S with hhd
  rw [crd_ef S hjk hlat]
  set c0 := c0Of S hlat
  set base : ∀ l, Site (nn h S.mT S.k l) := LevelsBridge.baseOf h S.mT S.k c0 j
  have himg : ∀ l x' (w : Site (nn h S.mT S.k l)), BoxGeometry.Lat (Lz h) l x' →
      w = img h (base l) l (x' + Lz h ^ l • rep (img h (base l) l x') h w) := fun l x' w hx' => by
    rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), BoxGeometry.Lat (Lz h) l x' → BoxGeometry.Lat (Lz h) l (x' + Lz h ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l x' (w : Site (nn h S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l) hw ν, smul_add, add_assoc]
  have key : ∀ l, l ≤ j → ∀ κ x', BoxGeometry.Lat (Lz h) l x' → Rg h j μ l x' →
      Rg h j μ l (x' + Lz h ^ l • Pi.single κ 1) → ConeB h S.mT S.k (PD S ΩD) l κ (img h (base l) l x') := by
    intro l
    induction l with
    | zero =>
        intro _ κ x' _ h1 h2
        show PD S ΩD κ (img h (base 0) 0 x')
        rw [show base 0 = y from baseOf_zero S hlat, img_zero]
        refine ⟨memD_QB S hRM hD hW hq hj x' h1, ?_⟩
        rw [← cast_add_single]
        exact memD_QB S hRM hD hW hq hj _ h2
    | succ l ih =>
        intro hl κ x' hx' h1 h2
        have hlk : l < S.k := lt_of_lt_of_le (by omega) hjk
        have hup := LevelsBridge.up_img h S.mT S.k base l hlk
          (LevelsBridge.base_up h S.mT S.k c0 j l (by omega) hlk) x' hx'
        have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
          (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
        intro ρ z hb
        rw [hup] at hb
        rw [himg l x' z hx'l]
        refine ih (by omega) ρ _ (hlatv l x' _ hx'l) (rg_box h1 h2 hb.1) ?_
        rw [hsucc l x' z κ ρ hb.1]
        exact rg_box h1 h2 hb.2
  have h0 := key j le_rfl μ 0 (fun σ => dvd_zero _) (fun σ => by
      have : (0 : ℤ) ≤ if σ = μ ∨ σ = μ then Lz h ^ j else 0 := by
        split_ifs <;> [exact pow_nonneg (by unfold Lz; omega) _; exact le_rfl]
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, Pi.zero_apply]; exact ⟨le_rfl, by linarith⟩)
    (fun σ => by
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul]
      by_cases hσ : σ = μ
      · subst hσ; simp; exact pow_nonneg (by unfold Lz; omega) _
      · simp [Pi.single_apply, hσ])
  have hi0 : img h (base j) j 0 = base j := by
    funext σ; simp [img, qt, ofs]
  rw [hi0] at h0
  exact h0

set_option maxHeartbeats 3200000 in
/-- **The cone of a point of `𝐁` of the scale `j ≥ 1` lies in a wide `Ω_D`.** -/
theorem coneP_detB (hRM : 2 * (S.L : ℝ) ≤ RMS)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
    {ΩD : Set (Site NF)} (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD) (hW : WideDom S ΩD)
    {y : Site NF} (hy : y ∈ detB S.toDomSeq) (hj : 1 ≤ jj y) :
    ConeP (SequenceAverages.hS S) S.mT S.k (PD S ΩD) (jj y) (SequenceAverages.crd S (jj y) (S.ef y)) := by
  classical
  obtain ⟨hlat, hjk, -⟩ := detB_facts S hy
  set j := jj y with hjd
  set h := SequenceAverages.hS S with hhd
  rw [crd_ef S hjk hlat]
  set c0 := c0Of S hlat
  set base : ∀ l, Site (nn h S.mT S.k l) := LevelsBridge.baseOf h S.mT S.k c0 j
  have himg : ∀ l x' (w : Site (nn h S.mT S.k l)), BoxGeometry.Lat (Lz h) l x' →
      w = img h (base l) l (x' + Lz h ^ l • rep (img h (base l) l x') h w) := fun l x' w hx' => by
    rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), BoxGeometry.Lat (Lz h) l x' → BoxGeometry.Lat (Lz h) l (x' + Lz h ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l x' (w : Site (nn h S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l) hw ν, smul_add, add_assoc]
  have keyB : ∀ l, l ≤ j → ∀ κ x', BoxGeometry.Lat (Lz h) l x' → Rg h j 0 l x' →
      Rg h j 0 l (x' + Lz h ^ l • Pi.single κ 1) → ConeB h S.mT S.k (PD S ΩD) l κ (img h (base l) l x') := by
    intro l
    induction l with
    | zero =>
        intro _ κ x' _ h1 h2
        show PD S ΩD κ (img h (base 0) 0 x')
        rw [show base 0 = y from baseOf_zero S hlat, img_zero]
        refine ⟨memD_detB S hRM hD hW hy hj x' h1, ?_⟩
        rw [← cast_add_single]
        exact memD_detB S hRM hD hW hy hj _ h2
    | succ l ih =>
        intro hl κ x' hx' h1 h2
        have hlk : l < S.k := lt_of_lt_of_le (by omega) hjk
        have hup := LevelsBridge.up_img h S.mT S.k base l hlk
          (LevelsBridge.base_up h S.mT S.k c0 j l (by omega) hlk) x' hx'
        have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
          (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
        intro ρ z hb
        rw [hup] at hb
        rw [himg l x' z hx'l]
        refine ih (by omega) ρ _ (hlatv l x' _ hx'l) (rg_box h1 h2 hb.1) ?_
        rw [hsucc l x' z κ ρ hb.1]
        exact rg_box h1 h2 hb.2
  have keyP : ∀ l, l ≤ j → ∀ x', BoxGeometry.Lat (Lz h) l x' → (∀ σ, -Hw h j l ≤ x' σ ∧ x' σ ≤ Hw h j l) →
      ConeP h S.mT S.k (PD S ΩD) l (img h (base l) l x') := by
    intro l
    induction l with
    | zero => intro _ _ _ _; trivial
    | succ l ih =>
        intro hl x' hx' hxb
        have hlk : l < S.k := lt_of_lt_of_le (by omega) hjk
        have hup := LevelsBridge.up_img h S.mT S.k base l hlk
          (LevelsBridge.base_up h S.mT S.k c0 j l (by omega) hlk) x' hx'
        have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
          (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
        have hLj : (0 : ℤ) ≤ Lz h ^ j := pow_nonneg (by unfold Lz; omega) _
        have hpow : Lz h ^ (l + 1) ≤ Lz h ^ j := pow_le_pow_right₀ (by unfold Lz; omega) (by omega)
        have hLp : (0 : ℤ) ≤ Lz h ^ (l + 1) := pow_nonneg (by unfold Lz; omega) _
        have h1' : Rg h j 0 (l + 1) x' := fun σ => by
          have : (0 : ℤ) ≤ if σ = 0 ∨ σ = 0 then Lz h ^ j else 0 := by
            split_ifs <;> [exact hLj; exact le_rfl]
          exact ⟨(hxb σ).1, by linarith [(hxb σ).2]⟩
        have h2' : Rg h j 0 (l + 1) (x' + Lz h ^ (l + 1) • Pi.single 0 1) := fun σ => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hσ : σ = 0
          · subst hσ
            simp only [Pi.single_eq_same, mul_one, or_self, if_true]
            constructor <;> linarith [(hxb 0).1, (hxb 0).2]
          · simp only [Pi.single_eq_of_ne hσ, mul_zero, add_zero]; exact h1' σ
        refine ⟨fun ν z hb => ?_, fun xx => ?_⟩
        · rw [hup] at hb
          rw [himg l x' z hx'l]
          refine keyB l (by omega) ν _ (hlatv l x' _ hx'l) (rg_box h1' h2' hb.1) ?_
          rw [hsucc l x' z 0 ν hb.1]
          exact rg_box h1' h2' hb.2
        · rw [hup, img_add (base l) hx'l]
          refine ih (by omega) _ (hlatv l x' _ hx'l) (fun σ => ?_)
          have hv := offP_inM h xx σ
          have hb := hxb σ
          have hHw := Hw_step h j l
          have hLl : (0 : ℤ) ≤ Lz h ^ l := pow_nonneg (by unfold Lz; omega) _
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hm1 : -(h : ℤ) * Lz h ^ l ≤ Lz h ^ l * offP h xx σ := by nlinarith [hv.1]
          have hm2 : Lz h ^ l * offP h xx σ ≤ (h : ℤ) * Lz h ^ l := by nlinarith [hv.2]
          constructor <;> linarith
  have h0 := keyP j le_rfl 0 (fun σ => dvd_zero _) (fun σ => by simp [Hw])
  have hi0 : img h (base j) j 0 = base j := by
    funext σ; simp [img, qt, ofs]
  rw [hi0] at h0
  exact h0

end SFBounds
end CoreLean

end
