module

public import CoreLean.ParamLocR
public import CoreLean.GridMaps
public import CoreLean.NearGraph

@[expose] public section

/-! # Offsets, fine sites, and cells under grid maps

Elementary facts used by the grid maps of every layer: a grid map is, on small boxes in its set, the permutation of the
directions followed by a translation (`GridMap.map_ofs`, `GridMap.ofs_mem_image_iff`) and carries the fine balls about the sites of its set
(`GridMap.ball_iff`); a cube of an odd grid lies in a union of cubes of an odd grid iff the fine sites of the cube do
(`cell_sub_iff`).
* `vma_ofs_sub`, `ofs_vma`, `GridMap.map_ofs`, `GridMap.ofs_mem_image_iff`, `a0_pos`, `ef_crd_of_lat`,
  `exists_fine_near`, `norm_ef_sub`, `norm_ef_sub_lat`, `dinf_ofs_le`, `mem_of_unit`, `cell_sub_iff`,
  `GridMap.ball_iff`, `lat_mul_sub`, `ef_inj`, `crd_ef0`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies SequenceAverages LatticePaths RetainedSmallField

section Offsets

variable {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- The offset of a small integer vector: `vma(ofs y v - y) = v`. -/
lemma vma_ofs_sub {N0 : ℕ} [NeZero N0] (y : Site N0) (v : Fin 4 → ℤ) (hv : ∀ i, 2 * |v i| < (N0 : ℤ)) (i : Fin 4) :
    (ofs y v i - y i).valMinAbs = v i := by
  have e : ofs y v i - y i = ((v i : ℤ) : ZMod N0) := by unfold ofs; simp
  rw [e]
  have h := hv i
  have h1 := neg_abs_le (v i)
  have h2 := le_abs_self (v i)
  exact Blocks.valMinAbs_intCast (by omega) (by omega)

/-- Every site is the base point shifted by the minimal representatives of the differences. -/
lemma ofs_vma {N0 : ℕ} [NeZero N0] (x y : Site N0) : y = ofs x (fun i => (y i - x i).valMinAbs) := by
  funext i
  unfold ofs
  simp [ZMod.coe_valMinAbs]

/-- **A grid map on the small boxes in `X`**: `τ(x + w) = τ(x) + Pw`, `(Pw)_{σ(μ)} = w_μ`. -/
lemma GridMap.map_ofs (τ : GridMap T T' n X) {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X) {w : Fin 4 → ℤ}
    (hxw : ofs x w ∈ X) (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 T : ℤ))
    (hw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ)) : τ.map (ofs x w) = ofs (τ.map x) (w ∘ τ.σ.symm) := by
  funext i'
  obtain ⟨i, rfl⟩ := τ.σ.surjective i'
  have h := τ.valMinAbs_sub hxw hx i
  rw [vma_ofs_sub x w hw i] at h
  have h2 := vma_ofs_sub (τ.map x) (w ∘ τ.σ.symm) (fun i => hw' _) (τ.σ i)
  rw [Function.comp_apply, Equiv.symm_apply_apply] at h2
  have e : τ.map (ofs x w) (τ.σ i) - τ.map x (τ.σ i) = ofs (τ.map x) (w ∘ τ.σ.symm) (τ.σ i) - τ.map x (τ.σ i) := by
    rw [← ZMod.coe_valMinAbs (τ.map (ofs x w) (τ.σ i) - τ.map x (τ.σ i)), h, ← h2, ZMod.coe_valMinAbs]
  exact sub_left_injective e

/-- **A site at a small offset from a site of `X` lies in `A ⊂ X` iff its image offset lies in `τ(A)`.** -/
theorem GridMap.ofs_mem_image_iff {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}
    (τ : GridMap T T' n X) {A : Set (Site (SequenceAverages.N0 T))} (hA : A ⊆ X) {x₀ : Site (SequenceAverages.N0 T)}
    (hx₀ : x₀ ∈ X) {w : Fin 4 → ℤ} (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 T : ℤ))
    (hw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ)) :
    ofs (τ.map x₀) (w ∘ τ.σ.symm) ∈ τ.map '' A ↔ ofs x₀ w ∈ A := by
  constructor
  · rintro ⟨y, hy, hye⟩
    have e : (fun i => (y i - x₀ i).valMinAbs) = w := by
      funext i
      rw [← τ.valMinAbs_sub (hA hy) hx₀ i, hye, vma_ofs_sub _ (w ∘ τ.σ.symm) (fun i => hw' _) (τ.σ i), Function.comp_apply,
        Equiv.symm_apply_apply]
    rw [ofs_vma x₀ y, e] at hy
    exact hy
  · intro h
    exact ⟨_, h, τ.map_ofs hx₀ (hA h) hw hw'⟩


/-- The lattice of the side `ka` lies in the lattice of the side `a`. -/
lemma lat_mul_sub {p a : ℝ} (k : ℕ) {c : Tor p} (hc : c ∈ Lat p ((k : ℝ) * a)) : c ∈ Lat p a := by
  intro ν
  obtain ⟨r, hr⟩ := hc ν
  exact ⟨r * k, by rw [hr]; push_cast; ring_nf⟩

end Offsets

section Gen

variable (S : SeqDom)

local notation "Torus" => Tor (ellT S.L S.mT)

/-- A lattice point of a grid whose side is a multiple of `a₀` is the point of its fine site. -/
lemma ef_crd_of_lat {k : ℕ} {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) ((k : ℝ) * SequenceAverages.a0 S)) :
    S.ef (crd S 0 c) = c := by
  refine BlockFormDirichlet.LayerBump.ef_crd0 S ?_
  show c ∈ Lat (ellT S.L S.mT) (sp S.L S.k 0)
  have h0 : sp S.L S.k 0 = eta S.L S.k := by simp [sp]
  rw [h0]
  exact lat_mul_sub k hc

/-- Every point of the torus lies within `a₀/2` of a fine site. -/
lemma exists_fine_near (p : Torus) : ∃ y : Site (SequenceAverages.N0 S), ‖p - S.ef y‖ ≤ SequenceAverages.a0 S / 2 := by
  obtain ⟨c, hc, hpc⟩ := cells_cover (p := ellT S.L S.mT) (CoreLean.SequenceAverages.a0_pos S) p
  refine ⟨crd S 0 c, ?_⟩
  have hc' : c ∈ Lat (ellT S.L S.mT) (((1 : ℕ) : ℝ) * SequenceAverages.a0 S) := by simpa using hc
  rw [ef_crd_of_lat S hc']
  exact mem_cell.1 hpc

variable {S}

/-- The distance of two fine sites, and the distance bound `‖ef y − c‖ ≤ ma₀` as `d_∞ ≤ m`. -/
lemma norm_ef_sub (y x : Site (SequenceAverages.N0 S)) :
    ‖S.ef y - S.ef x‖ = (Blocks.dinf y x : ℝ) * SequenceAverages.a0 S := by
  rw [← dist_eq_norm, dist_ef_eq]

/-- The distance of a fine site from a lattice point of a grid of a side `ka₀`. -/
lemma norm_ef_sub_lat {k : ℕ} {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) ((k : ℝ) * SequenceAverages.a0 S)) (y : Site (SequenceAverages.N0 S)) :
    ‖S.ef y - c‖ = (Blocks.dinf y (crd S 0 c) : ℝ) * SequenceAverages.a0 S := by
  calc ‖S.ef y - c‖ = ‖S.ef y - S.ef (crd S 0 c)‖ := by rw [ef_crd_of_lat S hc]
    _ = _ := norm_ef_sub y _

/-- The `ℓ^∞`-distance of a site from its shift by `w` is at most `max |w_ν|`. -/
lemma dinf_ofs_le (x : Site (SequenceAverages.N0 S)) {w : Fin 4 → ℤ} {r : ℕ} (hw : ∀ i, |w i| ≤ (r : ℤ)) :
    Blocks.dinf (ofs x w) x ≤ r := by
  unfold Blocks.dinf
  refine Finset.sup_le fun ν _ => ?_
  have e : ofs x w ν - x ν = ((w ν : ℤ) : ZMod (SequenceAverages.N0 S)) := by unfold ofs; simp
  rw [e]
  refine (Blocks.cd_intCast_le _).trans ?_
  have h := hw ν
  zify
  exact h

/-- `ef` is injective. -/
lemma ef_inj {x y : Site (SequenceAverages.N0 S)} (h : S.ef x = S.ef y) : x = y :=
  emb_injective S.Lpos (SequenceAverages.N0_eq S) h

/-- The fine site of the point of a fine site. -/
lemma crd_ef0 (x : Site (SequenceAverages.N0 S)) : crd S 0 (S.ef x) = x := by
  refine ef_inj ?_
  refine BlockFormDirichlet.LayerBump.ef_crd0 S ?_
  exact SeqDom.ef_mem_TL_of S (fun μ => ⟨((x μ).val : ℤ), by simp⟩)

variable {h hZ : ℕ} {C : Set (Tor (ellT S.L S.mT))}

/-- **A point within `a₀/2` of a fine site of `Z` lies in `Z`.** -/
lemma mem_of_unit (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {y : Site (SequenceAverages.N0 S)}
    (hy : S.ef y ∈ cubesOf S (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) {p : Torus}
    (hp : ‖p - S.ef y‖ ≤ SequenceAverages.a0 S / 2) :
    p ∈ cubesOf S (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  have ha := CoreLean.SequenceAverages.a0_pos S
  obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
  refine Set.mem_iUnion₂.2 ⟨c, hc, mem_cell.2 ?_⟩
  have h1 := mem_cell.1 hyc
  rw [norm_ef_sub_lat (hC hc)] at h1
  have h2 : (Blocks.dinf y (crd S 0 c) : ℝ) ≤ h := by
    have : (Blocks.dinf y (crd S 0 c) : ℝ) * SequenceAverages.a0 S < ((h : ℝ) + 1) * SequenceAverages.a0 S := by
      push_cast at h1; nlinarith
    have h3 : (Blocks.dinf y (crd S 0 c) : ℝ) < (h : ℝ) + 1 := lt_of_mul_lt_mul_right this ha.le
    have h4 : Blocks.dinf y (crd S 0 c) < h + 1 := by exact_mod_cast h3
    exact_mod_cast (by omega : Blocks.dinf y (crd S 0 c) ≤ h)
  calc ‖p - c‖ = ‖(p - S.ef y) + (S.ef y - c)‖ := by congr 1; abel
    _ ≤ ‖p - S.ef y‖ + ‖S.ef y - c‖ := norm_add_le _ _
    _ ≤ SequenceAverages.a0 S / 2 + (h : ℝ) * SequenceAverages.a0 S := by
        refine add_le_add hp ?_
        rw [norm_ef_sub_lat (hC hc)]
        exact mul_le_mul_of_nonneg_right h2 ha.le
    _ = (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) / 2 := by push_cast; ring

/-- **A cube lies in a union of cubes iff the fine sites of the cube do.** -/
theorem cell_sub_iff (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {c : Tor (ellT S.L S.mT)} (hc : c ∈ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) :
    cell (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) c ⊆ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C ↔
      ∀ y, Blocks.dinf y (crd S 0 c) ≤ h →
        S.ef y ∈ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  have ha := CoreLean.SequenceAverages.a0_pos S
  constructor
  · intro hsub y hy
    refine hsub (mem_cell.2 ?_)
    rw [norm_ef_sub_lat hc]
    have : (Blocks.dinf y (crd S 0 c) : ℝ) ≤ h := by exact_mod_cast hy
    push_cast
    nlinarith
  · intro hb p hp
    have hN : (0 : ℕ) < SequenceAverages.N0 S := Nat.pos_of_ne_zero (NeZero.ne _)
    have hper : ellT S.L S.mT = (SequenceAverages.N0 S : ℝ) * SequenceAverages.a0 S :=
      ellT_eq_N S.Lpos (SequenceAverages.N0_eq S)
    rw [cell_eq_biUnion ha hN hper rfl hc] at hp
    simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff] at hp
    obtain ⟨x, ⟨hxl, hxc⟩, hpx⟩ := hp
    have hx1 : x ∈ Lat (ellT S.L S.mT) (((1 : ℕ) : ℝ) * SequenceAverages.a0 S) := by simpa using hxl
    have hex := ef_crd_of_lat S hx1
    have hd : Blocks.dinf (crd S 0 x) (crd S 0 c) ≤ h := by
      have h1 := mem_cell.1 hxc
      rw [← hex, norm_ef_sub_lat hc] at h1
      have h2 : (Blocks.dinf (crd S 0 x) (crd S 0 c) : ℝ) < (h : ℝ) + 1 := by
        have : (Blocks.dinf (crd S 0 x) (crd S 0 c) : ℝ) * SequenceAverages.a0 S <
            ((h : ℝ) + 1) * SequenceAverages.a0 S := by push_cast at h1; nlinarith
        exact lt_of_mul_lt_mul_right this ha.le
      have h3 : Blocks.dinf (crd S 0 x) (crd S 0 c) < h + 1 := by exact_mod_cast h2
      omega
    have hy := hb _ hd
    rw [hex] at hy
    exact mem_of_unit hC (by rw [hex]; exact hy) (by rw [hex]; exact mem_cell.1 hpx)

end Gen

/-- **A grid map carries the fine balls about the sites of `X` in `A ⊂ X` onto the fine balls about their images in
`τ(A)`.** -/
theorem GridMap.ball_iff {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X)
    {A : Set (Site (SequenceAverages.N0 T))} (hA : A ⊆ X) {x₀ : Site (SequenceAverages.N0 T)} (hx₀ : x₀ ∈ X) {R : ℕ}
    (hR : 2 * R < SequenceAverages.N0 T) (hR' : 2 * R < SequenceAverages.N0 T') :
    (∀ y, Blocks.dinf y x₀ ≤ R → y ∈ A) ↔ (∀ y', Blocks.dinf y' (τ.map x₀) ≤ R → y' ∈ τ.map '' A) := by
  have hsm : ∀ {N0 : ℕ} [NeZero N0] (y x : Site N0), Blocks.dinf y x ≤ R →
      ∀ i, |(y i - x i).valMinAbs| ≤ (R : ℤ) := fun y x hd i => by
    have h1 : Blocks.cd (y i - x i) ≤ Blocks.dinf y x := Blocks.cd_le_dinf y x i
    have h2 : ((Blocks.cd (y i - x i) : ℕ) : ℤ) = |(y i - x i).valMinAbs| := Int.natCast_natAbs _
    rw [← h2]
    exact_mod_cast h1.trans hd
  have hw2 : ∀ {w : Fin 4 → ℤ}, (∀ i, |w i| ≤ (R : ℤ)) → (∀ i, 2 * |w i| < (SequenceAverages.N0 T : ℤ)) ∧
      (∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ)) := fun hw =>
    ⟨fun i => by have := hw i; have : (2 * R : ℤ) < SequenceAverages.N0 T := by exact_mod_cast hR
                 linarith,
     fun i => by have := hw i; have : (2 * R : ℤ) < SequenceAverages.N0 T' := by exact_mod_cast hR'
                 linarith⟩
  constructor
  · intro hb y' hy'
    have hw := hsm y' (τ.map x₀) hy'
    -- the offset of the preimage
    have hwσ : ∀ i, |(y' (τ.σ i) - τ.map x₀ (τ.σ i)).valMinAbs| ≤ (R : ℤ) := fun i => hw _
    obtain ⟨h1, h2⟩ := hw2 hwσ
    have e : (fun i => (y' i - τ.map x₀ i).valMinAbs) = (fun i => (y' (τ.σ i) - τ.map x₀ (τ.σ i)).valMinAbs) ∘ τ.σ.symm := by
      funext i; rw [Function.comp_apply, Equiv.apply_symm_apply]
    rw [ofs_vma (τ.map x₀) y', e]
    exact (τ.ofs_mem_image_iff hA hx₀ h1 h2).2 (hb _ (dinf_ofs_le x₀ hwσ))
  · intro hb y hy
    have hw := hsm y x₀ hy
    obtain ⟨h1, h2⟩ := hw2 hw
    rw [ofs_vma x₀ y]
    exact (τ.ofs_mem_image_iff hA hx₀ h1 h2).1 (hb _ (dinf_ofs_le (τ.map x₀) fun i => hw _))

end GridMaps
end CoreLean
