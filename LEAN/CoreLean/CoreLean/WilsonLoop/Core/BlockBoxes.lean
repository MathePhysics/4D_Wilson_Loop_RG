module

public import CoreLean.WilsonLoop.Core.ConeMeanTransports
public import CoreLean.WilsonLoop.Core.FaceLift
public import CoreLean.WilsonLoop.Core.LabelShift

/-!
# The blocks and the boxes of the averages of one step

The average of one step at a bond of `T^{(j+1)}` reads the bonds of `T^{(j)}` in the box of its two
blocks, and the curl of an average at a plaquette reads those in the box of its four blocks. This
file has the geometry of these sets: which blocks lie in which box, and which bonds and plaquettes
of `T^{(j+1)}` read a given site of `T^{(j)}`.

## Main definitions

* `CoreLean.MultiscaleAverages.blockIndex`: the block of a site; it is `WilsonLoop.blockSite` on the
  lattices `T^{(j)}` (`blockIndex_eq_blockSite`).
* `CoreLean.MultiscaleAverages.readers`, `plaqReaders`: the at most two bonds of each direction, and
  the at most four plaquettes of each plane, whose boxes contain a site.

## Main statements

* `CoreLean.regB_subset_boxR`, `regB_cPlus_subset_boxR`, `regB_ofs_subset_boxR`,
  `MultiscaleAverages.regB_corners_subset_boxR`: the blocks in the box of a bond and of a plaquette.
* `CoreLean.ofs_mem_boxR`, `MultiscaleAverages.line_mem_box`: the lines of a bond lie in its box.
* `CoreLean.MultiscaleAverages.mem_readers_of_boxBond`, `mem_plaqReaders`.
* `CoreLean.MultiscaleAverages.boxBond_blockIndex_sub`: the bonds in the direction `μ` from the
  blocks of `s - t e_μ`, `t < L`, read the bond `(s, μ)`.

## References

* Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), the proofs of
  `lem:average-square`, `lem:curl-average` and `lem:divergence-relations`.
* Core, `eq:block-average`, `prop:relative-average`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AxialReference RegularAverages BlockHolonomies
  WilsonLoop Blocks

/-- The points on the upper face of a block in the direction `κ` are those with the last
coordinate. -/
theorem BlockPaths.offP_eq_iff_eq_last {h : ℕ} {x : Pts h} {κ : Fin 4} :
    offP h x κ = h ↔ x κ = Fin.last (2 * h) := by
  rw [Fin.ext_iff, Fin.val_last, offP]
  omega

/-! ### The boxes of a bond and of a plaquette -/

section Box

variable {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ ν : Fin 4}

/-- Two sites of the box of a bond have the distance at most `4h + 1`. -/
theorem RelativeAverage.dinf_le_of_inBoxB {κ : Fin 4} {z z' : Site n}
    (hz : Bm y h z ∨ Bp y h κ z) (hz' : Bm y h z' ∨ Bp y h κ z') : dinf z z' ≤ 4 * h + 1 := by
  have key : ∀ {w : Site n}, Bm y h w ∨ Bp y h κ w →
      ∀ σ, -(h : ℤ) ≤ rep y h w σ ∧ rep y h w σ ≤ 3 * h + 1 := by
    rintro w (hw | hw) σ
    · have := hw σ
      omega
    · by_cases hσ : σ = κ
      · have := (hw σ).2 hσ
        omega
      · have := (hw σ).1 hσ
        omega
  refine Finset.sup_le fun σ _ ↦ ?_
  have e : z σ - z' σ = ((rep y h z σ - rep y h z' σ : ℤ) : ZMod n) := by
    rw [Int.cast_sub, rep_cast, rep_cast]
    ring
  rw [e]
  refine (cd_intCast_le _).trans ?_
  have h₁ := key hz σ
  have h₂ := key hz' σ
  omega

/-- The box of a bond lies in every set which contains the two blocks of the bond. -/
theorem mem_of_inBox {κ : Fin 4} {R : Set (Site n)} (h₀ : RegB y h ⊆ R)
    (h₁ : RegB (cPlus y κ h) h ⊆ R) {z : Site n} (hz : Bm y h z ∨ Bp y h κ z) : z ∈ R :=
  hz.elim (fun hz ↦ h₀ (mem_regB_of_bm hz)) fun hz ↦ h₁ (mem_regB_cPlus_of_bp hz)

/-- The blocks of the corners of a plaquette lie in its box. -/
theorem regB_ofs_subset_boxR (hμν : μ ≠ ν) {c : Fin 4 → ℤ} (hc : IsCorner (2 * h + 1) μ ν c) :
    RegB (ofs y c) h ⊆ boxR y (loD h) (hiD h μ ν) := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨c + v, corner_inD rfl hμν hc hv, LatticePaths.ofs_ofs _ _ _⟩

/-- The block of the second end of a bond lies in the box of the bond. -/
theorem regB_cPlus_subset_boxR (y : Site n) (κ : Fin 4) :
    RegB (cPlus y κ h) h ⊆ boxR y (loD h) (hiD h κ κ) := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨Pi.single κ ((2 * h + 1 : ℕ) : ℤ) + v, fun σ ↦ ?_,
    by rw [cPlus, LatticePaths.ofs_ofs]⟩
  have := hv σ
  by_cases hσ : σ = κ
  · subst hσ
    simp only [loD, hiD, Pi.add_apply, Pi.single_eq_same, or_self, ite_true]
    omega
  · simpa [loD, hiD, hσ] using this

/-- The points of the lines of a bond, with their ends, lie in the box of the bond. -/
theorem ofs_mem_boxR {y : Site n} {κ : Fin 4} {v : Fin 4 → ℤ} (hv : InM h v)
    {i : ℕ} (hi : i ≤ 2 * h + 1) : ofs y v + i • unit n κ ∈ boxR y (loD h) (hiD h κ κ) := by
  refine ⟨v + Pi.single κ (i : ℤ), fun σ ↦ ?_, by rw [ofs_add_single, natCast_zsmul]⟩
  have := hv σ
  by_cases hσ : σ = κ
  · subst hσ
    simp only [loD, hiD, Pi.add_apply, Pi.single_eq_same, or_self, ite_true]
    omega
  · simpa [loD, hiD, hσ] using this

/-- The block of the first end of a bond lies in the box of the bond. -/
theorem regB_subset_boxR (y : Site n) (κ : Fin 4) :
    RegB y h ⊆ boxR y (loD h) (hiD h κ κ) := by
  rintro _ ⟨v, hv, rfl⟩
  simpa using ofs_mem_boxR (y := y) (κ := κ) hv (Nat.zero_le _)

/-- The point before a point of the second block of a bond lies in its box. -/
theorem sub_unit_mem_boxR {y z : Site n} {κ : Fin 4}
    (hz : z ∈ RegB (cPlus y κ h) h) : z - unit n κ ∈ boxR y (loD h) (hiD h κ κ) := by
  obtain ⟨v, hv, rfl⟩ := hz
  refine ⟨Pi.single κ ((2 * h : ℕ) : ℤ) + v, fun σ ↦ ?_, ?_⟩
  · have := hv σ
    by_cases hσ : σ = κ
    · subst hσ
      simp only [loD, hiD, Pi.add_apply, Pi.single_eq_same, or_self, ite_true]
      omega
    · simpa [loD, hiD, hσ] using this
  · rw [sub_eq_iff_eq_add, ← ofs1, cPlus, LatticePaths.ofs_ofs]
    congr 1
    rw [add_right_comm, ← Pi.single_add]
    push_cast
    rfl

end Box

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- The blocks of the four corners of a plaquette `p_{μν}(y)` of `T^{(j+1)}` lie in its box. -/
theorem regB_corners_subset_boxR (hj : j < k) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (y : Site (nn h m k (j + 1))) :
    RegB (up h m k j y) h ⊆ boxR (up h m k j y) (loD h) (hiD h μ ν) ∧
      RegB (up h m k j (y + unit _ μ)) h ⊆ boxR (up h m k j y) (loD h) (hiD h μ ν) ∧
      RegB (up h m k j (y + unit _ ν)) h ⊆ boxR (up h m k j y) (loD h) (hiD h μ ν) ∧
      RegB (up h m k j (y + unit _ μ + unit _ ν)) h ⊆
        boxR (up h m k j y) (loD h) (hiD h μ ν) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := regB_ofs_subset_boxR (h := h) (y := up h m k j y) hμν (c := 0) (by simp [IsCorner])
    rwa [ofs_zero] at this
  · rw [← cPlus_up hj]
    exact regB_ofs_subset_boxR hμν ⟨by simp, by simp [hμν.symm], fun σ hσ _ ↦ by simp [hσ]⟩
  · rw [← cPlus_up hj]
    exact regB_ofs_subset_boxR hμν ⟨by simp [hμν], by simp, fun σ _ hσ ↦ by simp [hσ]⟩
  · rw [← cPlus_up hj, cPlus, ← cPlus_up hj, cPlus, LatticePaths.ofs_ofs]
    exact regB_ofs_subset_boxR hμν
      ⟨by simp [hμν], by simp [hμν.symm], fun σ hσ hσ' ↦ by simp [hσ, hσ']⟩

/-! ### The blocks -/

/-- **The block of a site**: the site `y` of `T^{(j+1)}` with `s ∈ B(Ly)`. -/
def blockIndex (hj : j < k) (s : Site (nn h m k j)) : Site (nn h m k (j + 1)) :=
  ((Equiv.ofBijective _ (RetainedUnit.blockDec_bijective h m k j hj)).symm s).1

@[simp]
theorem blockIndex_ofs (hj : j < k) (y : Site (nn h m k (j + 1))) (x : Pts h) :
    blockIndex hj (ofs (up h m k j y) (offP h x)) = y :=
  congrArg Prod.fst ((Equiv.ofBijective _
    (RetainedUnit.blockDec_bijective h m k j hj)).symm_apply_apply (y, x))

/-- Every site is a point of its block. -/
theorem exists_eq_ofs_blockIndex (hj : j < k) (s : Site (nn h m k j)) :
    ∃ x : Pts h, s = ofs (up h m k j (blockIndex hj s)) (offP h x) :=
  ⟨_, ((Equiv.ofBijective _
    (RetainedUnit.blockDec_bijective h m k j hj)).apply_symm_apply s).symm⟩

/-- The block of a point given by its offset from the centre. -/
theorem blockIndex_ofs_of_inM (hj : j < k) (y : Site (nn h m k (j + 1))) {v : Fin 4 → ℤ}
    (hv : InM h v) : blockIndex hj (ofs (up h m k j y) v) = y := by
  have e : offP h (fun σ ↦ ⟨(v σ + h).toNat, by have := hv σ; omega⟩) = v := funext fun σ ↦ by
    have := hv σ
    simp only [offP]
    omega
  rw [← e, blockIndex_ofs]

/-- The index of a point in the initial block (Core, `prop:relative-average`(i)). -/
theorem blockIndex_of_bm (hj : j < k) {y : Site (nn h m k (j + 1))}
    {s : Site (nn h m k j)}
    (hs : Bm (up h m k j y) h s) : blockIndex hj s = y := by
  rw [← StraightExtension.ofs_rep (up h m k j y) h s, blockIndex_ofs_of_inM hj y hs]

/-- The index of a point in the terminal block (Core, `prop:relative-average`(i)). -/
theorem blockIndex_of_bp (hj : j < k) {y : Site (nn h m k (j + 1))}
    {s : Site (nn h m k j)} {μ : Fin 4}
    (hs : Bp (up h m k j y) h μ s) : blockIndex hj s = y + unit _ μ := by
  have hmem := mem_regB_cPlus_of_bp hs
  rw [cPlus_up hj] at hmem
  obtain ⟨v, hv, rfl⟩ := hmem
  exact blockIndex_ofs_of_inM hj _ hv

/-- The two blocks read by a coarse bond have its two endpoints as indices
(Core, `prop:relative-average`(i)). -/
theorem blockIndex_of_inBoxB (hj : j < k) {y : Site (nn h m k (j + 1))}
    {s : Site (nn h m k j)} {μ : Fin 4}
    (hs : InBoxB (up h m k j y) h μ s) :
    blockIndex hj s = y ∨ blockIndex hj s = y + unit _ μ := by
  exact Or.imp (blockIndex_of_bm hj) (blockIndex_of_bp hj) hs

/-- `blockIndex` is the blocking `WilsonLoop.blockSite` of a lattice, on the lattices `T^{(j)}`. -/
theorem blockIndex_eq_blockSite (hj : j < k) (s : Site (nn h m k j)) :
    blockIndex hj s = blockSite (2 * h + 1) (nn h m k (j + 1)) s := by
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj s
  funext σ
  have hσ := congrFun hx σ
  rw [blockSite, hσ]
  refine (blockIdx_blockCtr_add_intCast (nn_succ h m k j hj).symm (odd_two_mul_add_one h) _ ?_).symm
  have := offP_inM h x σ
  omega

/-- The bonds of `T^{(j+1)}` whose averages can read the bonds which start at `s`. -/
def readers (hj : j < k) (s : Site (nn h m k j)) (κ : Fin 4) : Finset (Site (nn h m k (j + 1))) :=
  {blockIndex hj s, blockIndex hj s - unit _ κ}

/-- If the average at `(y, κ)` reads a bond which starts at `s`, then `y` is in `readers hj s κ`. -/
theorem mem_readers_of_boxBond (hj : j < k) {κ ν : Fin 4} {y : Site (nn h m k (j + 1))}
    {s : Site (nn h m k j)} (hb : BoxBond (up h m k j y) h κ ν s) : y ∈ readers hj s κ := by
  rcases blockIndex_of_inBoxB hj hb.1 with e | e <;> simp [readers, e]

/-- The points of the lines of a bond lie in its box. -/
theorem line_mem_box (hj : j < k) (y : Site (nn h m k (j + 1))) (μ : Fin 4) (x : Pts h) {t : ℕ}
    (ht : t < 2 * h + 1) :
    Bm (up h m k j y) h (ofs (up h m k j y) (offP h x) + t • unit _ μ) ∨
      Bp (up h m k j y) h μ (ofs (up h m k j y) (offP h x) + t • unit _ μ) :=
  bm_or_bp_of_mem_boxR (four_mul_add_two_le_nn h m k j hj) (ofs_mem_boxR (offP_inM h x) ht.le)

/-- A site lies in the box of the bond in the direction `μ` from the block of `s - t e_μ`. -/
theorem mem_box_blockIndex_sub (hj : j < k) (μ : Fin 4) (s : Site (nn h m k j)) {t : ℕ}
    (ht : t < 2 * h + 1) :
    Bm (up h m k j (blockIndex hj (s - t • unit _ μ))) h s ∨
      Bp (up h m k j (blockIndex hj (s - t • unit _ μ))) h μ s := by
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj (s - t • unit _ μ)
  have := line_mem_box hj (blockIndex hj (s - t • unit _ μ)) μ x ht
  rwa [← hx, sub_add_cancel] at this

/-- The average at the bond in the direction `μ` from the block of `s - t e_μ` reads the bond
`(s, μ)`: both `s` and `s + e_μ` lie in its box. -/
theorem boxBond_blockIndex_sub (hj : j < k) (μ : Fin 4) (s : Site (nn h m k j)) {t : ℕ}
    (ht : t < 2 * h + 1) :
    BoxBond (up h m k j (blockIndex hj (s - t • unit _ μ))) h μ μ s := by
  refine ⟨mem_box_blockIndex_sub hj μ s ht, ?_⟩
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj (s - t • unit _ μ)
  have := bm_or_bp_of_mem_boxR (by have := four_mul_add_two_le_nn h m k j hj; omega)
    (ofs_mem_boxR (y := up h m k j (blockIndex hj (s - t • unit _ μ))) (κ := μ)
      (offP_inM h x) (i := t + 1) (by omega))
  rwa [← hx, add_smul, one_smul, ← add_assoc, sub_add_cancel] at this

/-- The plaquettes in the plane `μν` of `T^{(j+1)}` whose boxes can contain the site `s`. -/
def plaqReaders (hj : j < k) (s : Site (nn h m k j)) (μ ν : Fin 4) :
    Finset (Site (nn h m k (j + 1))) :=
  {blockIndex hj s, blockIndex hj s - unit _ μ, blockIndex hj s - unit _ ν,
    blockIndex hj s - unit _ μ - unit _ ν}

/-- If the site `s` lies in the box of the plaquette `p_{μν}(y)`, then `y` is in
`plaqReaders hj s μ ν`. -/
theorem mem_plaqReaders (hj : j < k) {μ ν : Fin 4} (hμν : μ ≠ ν) {y : Site (nn h m k (j + 1))}
    {s : Site (nn h m k j)} (hs : s ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) :
    y ∈ plaqReaders hj s μ ν := by
  obtain ⟨v, hv, rfl⟩ := hs
  have hblock (y' : Site (nn h m k (j + 1))) (c : Fin 4 → ℤ)
      (hc : ofs (up h m k j y) c = up h m k j y') (hvc : InM h (v - c)) :
      blockIndex hj (ofs (up h m k j y) v) = y' := by
    rw [← blockIndex_ofs_of_inM hj y' hvc, ← hc, LatticePaths.ofs_ofs, add_sub_cancel]
  have hμ' := hv μ
  have hν' := hv ν
  have ho : ∀ σ, σ ≠ μ → σ ≠ ν → -(h : ℤ) ≤ v σ ∧ v σ ≤ h := fun σ h₁ h₂ ↦ by
    simpa [loD, hiD, h₁, h₂] using hv σ
  simp only [loD, hiD, true_or, or_true, ite_true] at hμ' hν'
  -- the corner whose block contains the site
  have key (p q : ℤ) (hp : -(h : ℤ) ≤ v μ - p ∧ v μ - p ≤ h)
      (hq : -(h : ℤ) ≤ v ν - q ∧ v ν - q ≤ h) : InM h (v - (Pi.single μ p + Pi.single ν q)) := by
    intro σ
    by_cases h₁ : σ = μ
    · subst h₁
      simpa [hμν] using hp
    · by_cases h₂ : σ = ν
      · subst h₂
        simpa [h₁] using hq
      · simpa [h₁, h₂] using ho σ h₁ h₂
  rw [plaqReaders]
  simp only [mem_insert, mem_singleton]
  rcases le_or_gt (v μ) h with h₁ | h₁ <;> rcases le_or_gt (v ν) h with h₂ | h₂
  · left
    exact (hblock y _ (by simp [ofs_zero]) (key 0 0 (by omega) (by omega))).symm
  · right; right; left
    rw [hblock (y + unit _ ν) _ (by rw [Pi.single_zero, zero_add, ← cPlus_up hj, cPlus])
      (key 0 ((2 * h + 1 : ℕ) : ℤ) (by omega) (by push_cast; omega)), add_sub_cancel_right]
  · right; left
    rw [hblock (y + unit _ μ) _ (by rw [Pi.single_zero, add_zero, ← cPlus_up hj, cPlus])
      (key ((2 * h + 1 : ℕ) : ℤ) 0 (by push_cast; omega) (by omega)), add_sub_cancel_right]
  · right; right; right
    rw [hblock (y + unit _ μ + unit _ ν) _ (by rw [← LatticePaths.ofs_ofs,
      ← cPlus_up hj, ← cPlus_up hj, cPlus, cPlus])
      (key ((2 * h + 1 : ℕ) : ℤ) ((2 * h + 1 : ℕ) : ℤ) (by push_cast; omega) (by push_cast; omega))]
    abel

end MultiscaleAverages

end CoreLean
