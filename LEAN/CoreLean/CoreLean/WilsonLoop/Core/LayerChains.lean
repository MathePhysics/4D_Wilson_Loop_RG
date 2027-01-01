module

public import CoreLean.WilsonLoop.Core.BlockGaugePaths
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.MinimalSequence
public import CoreLean.WilsonLoop.Core.SmallerSupport

/-!
# Chains of bonds of the layers

The points of the blocks of two sites `z` and `v` with `|z - v|_∞ ≤ K b(z)` are joined by a number of bonds of
the layers which is bounded by the block size and `K` only.  A function on the points of the blocks which is
related at the two ends of every bond of a layer is therefore related at the points of these blocks
(Core, `lem:collar-flow`, `eq:gauge-oscillation`).

Two neighbouring blocks of the same layer are the ends of a bond of this layer.  If one of them belongs to the
layer `j + 1` and the other one to the layer `j`, a bond of the layer `j + 1` joins the first one to the
centre of the cube of side `L^{j+1}` which contains the second one, and the cube consists of blocks
of the layer `j`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsLayerLink`: two sites which are the ends of a bond of a layer.
* `CoreLean.WilsonLoop.DomainSeq.IsLayerChain`: a chain of at most `n` such bonds.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsLayerChain.le_pow_mul`: a function along a chain.
* `CoreLean.WilsonLoop.DomainSeq.isLayerChain_bc_of_dinf_le`: the chain between two blocks.

## References

* Core `lem:collar-flow`, `def:sequence`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.DomainSeq

open Finset Blocks Transports SmallFieldBlocks

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **Two sites with the property `P` are the ends of a bond of a layer**, in one of the two orders. -/
def IsLayerLink (D : DomainSeq S e he R) (P : Site S.size → Prop) (y y' : Site S.size) : Prop :=
  P y ∧ P y' ∧ ∃ i, ∃ hi : i ≤ S.k, ∃ b ∈ D.layerBonds i hi,
    (y = (S.cells i hi).centre b.2 ∧ y' = (S.cells i hi).centre (b.2 + unit _ b.1)) ∨
      (y' = (S.cells i hi).centre b.2 ∧ y = (S.cells i hi).centre (b.2 + unit _ b.1))

/-- **A chain of at most `n` bonds of the layers**, whose ends have the property `P`. -/
def IsLayerChain (D : DomainSeq S e he R) (P : Site S.size → Prop) : ℕ → Site S.size → Site S.size → Prop
  | 0, y, y' => y = y'
  | n + 1, y, y' => ∃ w, IsLayerChain D P n y w ∧ (w = y' ∨ D.IsLayerLink P w y')

variable {D : DomainSeq S e he R} {P P' : Site S.size → Prop} {m n : ℕ} {x y z : Site S.size}

theorem IsLayerLink.symm (h : D.IsLayerLink P x y) : D.IsLayerLink P y x := by
  obtain ⟨h₁, h₂, i, hi, b, hb, h₃⟩ := h
  exact ⟨h₂, h₁, i, hi, b, hb, h₃.symm⟩

namespace IsLayerChain

theorem refl (n : ℕ) (x : Site S.size) : D.IsLayerChain P n x x := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact ⟨x, ih, Or.inl rfl⟩

theorem of_link (h : D.IsLayerLink P x y) : D.IsLayerChain P 1 x y := ⟨x, rfl, Or.inr h⟩

theorem trans (h : D.IsLayerChain P m x y) (h' : D.IsLayerChain P n y z) : D.IsLayerChain P (m + n) x z := by
  induction n generalizing z with
  | zero =>
    obtain rfl : y = z := h'
    exact h
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := h'
    exact ⟨w, ih hw, hw'⟩

theorem mono_length (h : D.IsLayerChain P m x y) (hmn : m ≤ n) : D.IsLayerChain P n x y := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact h.trans (refl l y)

theorem symm (h : D.IsLayerChain P n x y) : D.IsLayerChain P n y x := by
  induction n generalizing y with
  | zero => exact (show x = y from h).symm
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := h
    have h₁ : D.IsLayerChain P 1 y w := by
      rcases hw' with rfl | h₂
      · exact refl 1 w
      · exact of_link h₂.symm
    exact (h₁.trans (ih hw)).mono_length (Nat.add_comm 1 n).le

/-- **A function along a chain**: if `F(y') ≤ q F(y) + m` at the two ends of every bond, in both orders, then
`F(y') ≤ qⁿ (F(y) + n m)` at the ends of a chain of `n` bonds. -/
theorem le_pow_mul {F : Site S.size → ℝ} {q c : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c) (hF : ∀ y, 0 ≤ F y)
    (hlink : ∀ y y', D.IsLayerLink P y y' → F y' ≤ q * F y + c) (h : D.IsLayerChain P n x y) :
    F y ≤ q ^ n * (F x + n * c) := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  induction n generalizing y with
  | zero =>
    obtain rfl : x = y := h
    simp
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := h
    have h₁ : F y ≤ q * F w + c := by
      rcases hw' with rfl | h₂
      · have h₃ := mul_le_mul_of_nonneg_right hq (hF w)
        linarith only [h₃, hc]
      · exact hlink w y h₂
    have h₂ : q * F w ≤ q * (q ^ n * (F x + n * c)) := mul_le_mul_of_nonneg_left (ih hw) hq₀
    have h₃ : c ≤ q ^ (n + 1) * c := le_mul_of_one_le_left hc (one_le_pow₀ hq)
    have h₄ : q ^ (n + 1) * (F x + (n + 1 : ℕ) * c) =
        q * (q ^ n * (F x + n * c)) + q ^ (n + 1) * c := by push_cast; ring
    rw [h₄]
    linarith only [h₁, h₂, h₃]

/-- **A chain along a path of bonds of a coarser lattice**: chains of `l` bonds between the sites of the
two ends of every bond of a path of `m` bonds give a chain of `m l` bonds. -/
theorem of_bondPathIn {M : ℕ} {Q : Site M → Prop} {l : ℕ} {f : Site M → Site S.size} {a b : Site M}
    (hf : ∀ y μ, Q y → Q (y + unit M μ) → D.IsLayerChain P l (f y) (f (y + unit M μ)))
    (h : BondPathIn Q m a b) : D.IsLayerChain P (m * l) (f a) (f b) := by
  obtain ⟨γ, h₁, h₂, h₃, h₄⟩ := h.exists_forall_mem
  have key : ∀ (γ : List (Bond M)) (y : Site M), IsPath y γ → (∀ b ∈ γ, Q b.site ∧ Q b.plus) →
      D.IsLayerChain P (γ.length * l) (f y) (f (pend y γ)) := by
    intro γ
    induction γ with
    | nil =>
      intro y _ _
      exact refl _ (f y)
    | cons c γ ih =>
      intro y hp hb
      obtain ⟨rfl, hp⟩ := hp
      obtain ⟨hb₁, hb₂⟩ := List.forall_mem_cons.1 hb
      have h₅ : D.IsLayerChain P l (f c.site) (f c.plus) := by
        obtain ⟨w, ν, s⟩ := c
        cases s
        · have h₆ := hf (w - unit M ν) ν hb₁.2 (by rw [sub_add_cancel]; exact hb₁.1)
          rw [sub_add_cancel] at h₆
          exact h₆.symm
        · exact hf w ν hb₁.1 hb₁.2
      have h₆ := h₅.trans (ih c.plus hp hb₂)
      refine h₆.mono_length (le_of_eq ?_)
      rw [List.length_cons]; ring
  have h₅ := key γ a h₁ h₄
  rw [h₂] at h₅
  exact h₅.mono_length (Nat.mul_le_mul_right l h₃)

end IsLayerChain

/-! ### The scales of neighbouring cubes -/

variable (D)

/-- The domain `Ω_j` is a union of cubes of side `L^j`. -/
theorem le_sc_iff_of_cubeOf_eq {j : ℕ} (hj : j ≤ S.k) {x y : Site S.size}
    (h : (S.cells j hj).cubeOf x = (S.cells j hj).cubeOf y) : j ≤ D.toDomSeq.sc x ↔ j ≤ D.toDomSeq.sc y := by
  have key {x y : Site S.size} (h : (S.cells j hj).cubeOf x = (S.cells j hj).cubeOf y)
      (hx : j ≤ D.toDomSeq.sc x) : j ≤ D.toDomSeq.sc y := by
    have h₁ : x ∈ D.Ω j := D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x j).2 hx)
    have h₂ : y ∈ D.Ω j := D.isUnion_cells hj x h₁ (CubeGrid.mem_sites.2 h.symm)
    exact (D.toDomSeq.mem_iff y j).1 (D.mem_toDomSeq_Ω.2 h₂)
  exact ⟨key h, key h.symm⟩

/-- A bond is a bond of the layer `i` if the scales of its ends are at most `i` and one of them is `i`. -/
theorem mem_layerBonds_of_sc {i : ℕ} {hi : i ≤ S.k} {c : Site (S.cellNum i)} {μ : Fin 4}
    (h₁ : D.toDomSeq.sc ((S.cells i hi).centre c) ≤ i)
    (h₂ : D.toDomSeq.sc ((S.cells i hi).centre (c + unit _ μ)) ≤ i)
    (h₃ : i ≤ D.toDomSeq.sc ((S.cells i hi).centre c) ∨
      i ≤ D.toDomSeq.sc ((S.cells i hi).centre (c + unit _ μ))) : (μ, c) ∈ D.layerBonds i hi := by
  have hmem (w : Site S.size) (j : ℕ) : w ∈ D.Ω j ↔ j ≤ D.toDomSeq.sc w :=
    D.mem_toDomSeq_Ω.symm.trans (D.toDomSeq.mem_iff w j)
  refine (D.mem_layerBonds).2 ⟨?_, ?_, ?_⟩
  · exact h₃.imp (hmem _ i).2 (hmem _ i).2
  · exact fun h ↦ absurd ((hmem _ (i + 1)).1 h) (Nat.not_le.2 (Nat.lt_succ_of_le h₁))
  · exact fun h ↦ absurd ((hmem _ (i + 1)).1 h) (Nat.not_le.2 (Nat.lt_succ_of_le h₂))

/-- The point of the block of a site of the scale `j`. -/
theorem bc_eq_centre_of_sc_eq {x : Site S.size} {j : ℕ} (hj : D.toDomSeq.sc x = j) (hk : j ≤ S.k) :
    bc D.toDomSeq x = (S.cells j hk).centre ((S.cells j hk).cubeOf x) := by
  subst hj
  exact D.bc_toDomSeq_eq_centre_cubeOf x

/-- The distance of a site from the centre of its cube. -/
theorem two_mul_dinf_centre_cubeOf_lt {j : ℕ} (hk : j ≤ S.k) (x : Site S.size) :
    2 * dinf x ((S.cells j hk).centre ((S.cells j hk).cubeOf x)) < S.L ^ j := by
  have h := (S.cells j hk).dinf_centre_cubeOf_le x
  rw [Scales.cells_side] at h
  have h₁ : 0 < S.L ^ j := pow_pos S.L_pos j
  omega

/-- **A cube of side `L^{j+1}` which consists of blocks of the layer `j`**: its centre is joined to the
point of each of these blocks by at most `2L` bonds of the layer. -/
theorem isLayerChain_centre_bc {v : Site S.size} {j : ℕ} (hj : D.toDomSeq.sc v = j) (hJ : j + 1 ≤ S.k)
    (hP : ∀ w, 2 * dinf w ((S.cells (j + 1) hJ).centre ((S.cells (j + 1) hJ).cubeOf v)) < S.L ^ (j + 1) →
      P w ∧ j ≤ D.toDomSeq.sc w) :
    D.IsLayerChain P (2 * S.L) ((S.cells (j + 1) hJ).centre ((S.cells (j + 1) hJ).cubeOf v))
      (bc D.toDomSeq v) := by
  have hk : j ≤ S.k := (Nat.le_succ j).trans hJ
  obtain ⟨q, hq⟩ : ∃ q, q = (S.cells (j + 1) hJ).cubeOf v := ⟨_, rfl⟩
  rw [← hq] at hP ⊢
  obtain ⟨o, ho⟩ : ∃ o : Site (S.cellNum j), o = (S.cells j hk).cubeOf ((S.cells (j + 1) hJ).centre q) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Site (S.cellNum j), a = (S.cells j hk).cubeOf v := ⟨_, rfl⟩
  have hco : (S.cells j hk).centre o = (S.cells (j + 1) hJ).centre q := by
    rw [ho]; exact Scales.centre_cubeOf_centre hk hJ (Nat.le_succ j) q
  have hLj : 0 < S.L ^ j := pow_pos S.L_pos j
  have hax : 2 * dinf ((S.cells j hk).centre a) ((S.cells j hk).centre o) < S.L ^ (j + 1) := by
    have h₁ := two_mul_dinf_centre_cubeOf_lt (S := S) hJ ((S.cells j hk).centre a)
    have h₂ : (S.cells (j + 1) hJ).cubeOf ((S.cells j hk).centre a) = q := by
      rw [ha, hq]; exact Scales.cubeOf_centre_cubeOf hk hJ (Nat.le_succ j) v
    rw [h₂] at h₁
    rw [hco]; exact h₁
  have hcd (y : Site (S.cellNum j)) : dinf ((S.cells j hk).centre y) ((S.cells j hk).centre o) =
      S.L ^ j * dinf y o := Scales.dinf_centre_cells hk y o
  rw [hcd] at hax
  have hlen : d1 o a ≤ 2 * S.L := by
    have h₁ : S.L ^ j * (2 * dinf a o) < S.L ^ j * S.L := by
      rw [← pow_succ]
      refine lt_of_eq_of_lt ?_ hax
      ring
    have h₂ := lt_of_mul_lt_mul_left h₁ (Nat.zero_le _)
    have h₃ := Blocks.d1_le_four_dinf o a
    rw [Blocks.dinf_comm] at h₃
    omega
  have key (y : Site (S.cellNum j)) (hy : dinf y o ≤ dinf a o) :
      P ((S.cells j hk).centre y) ∧ D.toDomSeq.sc ((S.cells j hk).centre y) = j := by
    have h₁ : 2 * dinf ((S.cells j hk).centre y) ((S.cells (j + 1) hJ).centre q) < S.L ^ (j + 1) := by
      rw [← hco, hcd]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hy)) hax
    obtain ⟨h₂, h₃⟩ := hP _ h₁
    refine ⟨h₂, le_antisymm ?_ h₃⟩
    have h₄ : (S.cells (j + 1) hJ).cubeOf ((S.cells j hk).centre y) = q := by
      refine CubeGrid.mem_sites.1 (mem_siteBox.2 ?_)
      rw [Scales.cells_side]
      omega
    have h₅ := D.le_sc_iff_of_cubeOf_eq hJ (h₄.trans hq)
    by_contra hlt
    have h₆ := h₅.1 (by omega)
    omega
  have hpath := IsLayerChain.of_bondPathIn (D := D) (P := P) (l := 1) (f := fun y ↦ (S.cells j hk).centre y)
    (fun y μ hy hy' ↦ ?_) (bondPathIn_dinf o a)
  · simp only [hco] at hpath
    rw [D.bc_eq_centre_of_sc_eq hj hk, ← ha]
    exact hpath.mono_length (by omega)
  · obtain ⟨h₁, h₂⟩ := key y hy
    obtain ⟨h₃, h₄⟩ := key _ hy'
    exact IsLayerChain.of_link ⟨h₁, h₃, j, hk, (μ, y),
      D.mem_layerBonds_of_sc h₂.le h₄.le (Or.inl h₂.ge), Or.inl ⟨rfl, rfl⟩⟩

/-- **Two neighbouring cubes inside blocks**: the points of the blocks of two neighbouring cubes of side
`L^i`, which are not larger than the blocks, are joined by at most `2L + 1` bonds of the layers. -/
theorem isLayerChain_bc_of_bond (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ} (hi : i ≤ S.k) (y : Site (S.cellNum i))
    (μ : Fin 4) (h : i ≤ D.toDomSeq.sc ((S.cells i hi).centre y))
    (h' : i ≤ D.toDomSeq.sc ((S.cells i hi).centre (y + unit _ μ)))
    (hP : ∀ w, dinf ((S.cells i hi).centre y) w ≤
      3 * S.L ^ (D.toDomSeq.sc ((S.cells i hi).centre y) + 1) → P w) :
    D.IsLayerChain P (2 * S.L + 1) (bc D.toDomSeq ((S.cells i hi).centre y))
      (bc D.toDomSeq ((S.cells i hi).centre (y + unit _ μ))) := by
  have hL := S.L_pos
  have hpow {a b : ℕ} (hab : a ≤ b) : S.L ^ a ≤ S.L ^ b := Nat.pow_le_pow_right hL hab
  obtain ⟨u, hu⟩ : ∃ u, u = (S.cells i hi).centre y := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = (S.cells i hi).centre (y + unit _ μ) := ⟨_, rfl⟩
  have hd : dinf u u' ≤ S.L ^ i := by
    rw [hu, hu']; exact (S.cells i hi).dinf_centre_add_unit_le y μ
  have hcube (J : ℕ) (hiJ : i ≤ J) (hJ : J ≤ S.k) :
      (S.cells J hJ).cubeOf u' = (S.cells J hJ).cubeOf u ∨
        (S.cells J hJ).cubeOf u' = (S.cells J hJ).cubeOf u + unit _ μ := by
    have h₁ := (S.cellsOn hiJ hJ).cubeOf_add_unit y μ
    rw [Scales.cubeOf_cellsOn_eq_cubeOf_centre hiJ hJ, Scales.cubeOf_cellsOn_eq_cubeOf_centre hiJ hJ] at h₁
    rw [hu, hu']; exact h₁
  rw [← hu] at h hP ⊢
  rw [← hu'] at h' ⊢
  have hRM₁ : (S.L : ℝ) ≤ D.toDomSeq.RM := by
    rw [D.toDomSeq_RM]; exact_mod_cast (by omega : S.L ≤ R * S.L ^ e)
  have hs : D.toDomSeq.sc u' ≤ D.toDomSeq.sc u + 1 :=
    D.toDomSeq.sc_le_succ_of_dinf_le_pow hRM₁ (hd.trans (hpow h'))
  have hs' : D.toDomSeq.sc u ≤ D.toDomSeq.sc u' + 1 :=
    D.toDomSeq.sc_le_succ_of_dinf_le_pow hRM₁ ((Blocks.dinf_comm u' u).trans_le (hd.trans (hpow h)))
  have hcb (x : Site S.size) : D.toDomSeq.sc (bc D.toDomSeq x) = D.toDomSeq.sc x :=
    SmallFieldBlocks.sc_bc (S := D.toDomSeq) x
  have hk := D.toDomSeq.sc_le u
  have hk' := D.toDomSeq.sc_le u'
  have hk₁ : D.toDomSeq.k = S.k := rfl
  rw [hk₁] at hk hk'
  -- a site of a cube of the scale `J` which touches a block of this scale
  have hnear {w v c : Site S.size} {J : ℕ} (hv : D.toDomSeq.sc v = J) (hJ₁ : 1 ≤ J)
      (hw : dinf w v ≤ 2 * S.L ^ J) : J ≤ D.toDomSeq.sc w + 1 := by
    rw [← hv]
    refine D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred ?_
    rw [hv, D.toDomSeq_RM]
    have h₁ : 2 * S.L ^ J = 2 * S.L * S.L ^ (J - 1) := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hJ₁]
    have h₂ := hw.trans_eq h₁ |>.trans (Nat.mul_le_mul_right (S.L ^ (J - 1)) hRM)
    exact_mod_cast h₂
  rcases lt_trichotomy (D.toDomSeq.sc u) (D.toDomSeq.sc u') with hlt | heq | hgt
  · -- the second block is larger
    obtain ⟨j, hj⟩ : ∃ j, j = D.toDomSeq.sc u := ⟨_, rfl⟩
    have hJ' : D.toDomSeq.sc u' = j + 1 := by omega
    have hJ : j + 1 ≤ S.k := by omega
    have hij : i ≤ j + 1 := by omega
    rw [← hj] at hP
    have hne : ¬ (S.cells (j + 1) hJ).cubeOf u' = (S.cells (j + 1) hJ).cubeOf u := fun h₁ ↦ by
      have h₂ := (D.le_sc_iff_of_cubeOf_eq hJ h₁).1 hJ'.ge
      omega
    obtain ⟨p, hp₀⟩ : ∃ p : Site (S.cellNum (j + 1)), p = (S.cells (j + 1) hJ).cubeOf u := ⟨_, rfl⟩
    have hp : (S.cells (j + 1) hJ).cubeOf u' = p + unit (S.cellNum (j + 1)) μ := by
      rw [hp₀]; exact (hcube (j + 1) hij hJ).resolve_left hne
    have hup := two_mul_dinf_centre_cubeOf_lt (S := S) hJ u
    have hup' := two_mul_dinf_centre_cubeOf_lt (S := S) hJ u'
    rw [← hp₀] at hup
    have hi' := hpow hij
    have hbc' : bc D.toDomSeq u' = (S.cells (j + 1) hJ).centre (p + unit (S.cellNum (j + 1)) μ) := by
      rw [D.bc_eq_centre_of_sc_eq hJ' hJ, hp]
    have hsc' : D.toDomSeq.sc ((S.cells (j + 1) hJ).centre (p + unit (S.cellNum (j + 1)) μ)) = j + 1 :=
      (congrArg D.toDomSeq.sc hbc'.symm).trans ((hcb u').trans hJ')
    have hc₁ : D.IsLayerChain P (2 * S.L) ((S.cells (j + 1) hJ).centre p) (bc D.toDomSeq u) := by
      have h₁ := D.isLayerChain_centre_bc (P := P) hj.symm hJ (fun w hw ↦ ?_)
      · rw [← hp₀] at h₁; exact h₁
      · rw [← hp₀] at hw
        have h₁ := Blocks.dinf_triangle w ((S.cells (j + 1) hJ).centre p) u
        have h₂ := Blocks.dinf_triangle w u u'
        rw [Blocks.dinf_comm ((S.cells (j + 1) hJ).centre p) u] at h₁
        have h₃ := Blocks.dinf_comm u w
        refine ⟨hP w (by omega), ?_⟩
        have h₄ := hnear (w := w) (v := u') (c := u) hJ' (by omega) (by omega)
        omega
    have hlink : D.IsLayerLink P ((S.cells (j + 1) hJ).centre p) (bc D.toDomSeq u') := by
      refine ⟨hP _ (by omega), hP _ ?_, j + 1, hJ, (μ, p), D.mem_layerBonds_of_sc ?_ ?_ ?_, Or.inl ⟨rfl, hbc'⟩⟩
      · have h₁ := Blocks.dinf_triangle u u' (bc D.toDomSeq u')
        rw [D.bc_eq_centre_of_sc_eq hJ' hJ] at h₁ ⊢
        omega
      · by_contra hc
        have h₁ := (D.le_sc_iff_of_cubeOf_eq hJ (((S.cells (j + 1) hJ).cubeOf_centre p).trans hp₀)).1 (by omega)
        omega
      · exact hsc'.le
      · exact Or.inr hsc'.ge
    exact hc₁.symm.trans (IsLayerChain.of_link hlink)
  · -- two blocks of the same layer
    obtain ⟨j, hj⟩ : ∃ j, j = D.toDomSeq.sc u := ⟨_, rfl⟩
    have hj' : D.toDomSeq.sc u' = j := by omega
    have hjk : j ≤ S.k := by omega
    rw [← hj] at hP
    have hbc := D.bc_eq_centre_of_sc_eq hj.symm hjk
    have hbc' := D.bc_eq_centre_of_sc_eq hj' hjk
    rcases hcube j (by omega) hjk with h₁ | h₁
    · rw [hbc, hbc', h₁]; exact IsLayerChain.refl _ _
    have hup := two_mul_dinf_centre_cubeOf_lt (S := S) hjk u
    have hup' := two_mul_dinf_centre_cubeOf_lt (S := S) hjk u'
    have hi' := hpow (by omega : i ≤ j + 1)
    have hi'' := hpow (Nat.le_succ j)
    rw [Nat.succ_eq_add_one] at hi''
    have hsc : D.toDomSeq.sc ((S.cells j hjk).centre ((S.cells j hjk).cubeOf u)) = j := by
      rw [← hbc, hcb, hj]
    have hsc' : D.toDomSeq.sc ((S.cells j hjk).centre ((S.cells j hjk).cubeOf u + unit _ μ)) = j := by
      rw [← h₁, ← hbc', hcb, hj']
    refine (IsLayerChain.of_link (D := D) (P := P) ⟨?_, ?_, j, hjk, (μ, (S.cells j hjk).cubeOf u),
      D.mem_layerBonds_of_sc hsc.le hsc'.le (Or.inl hsc.ge), Or.inl ⟨hbc, ?_⟩⟩).mono_length (by omega)
    · rw [hbc]; exact hP _ (by omega)
    · refine hP _ ?_
      have h₂ := Blocks.dinf_triangle u u' (bc D.toDomSeq u')
      rw [hbc'] at h₂ ⊢
      omega
    · exact hbc'.trans (congrArg (S.cells j hjk).centre h₁)
  · -- the first block is larger
    obtain ⟨j, hj⟩ : ∃ j, j = D.toDomSeq.sc u' := ⟨_, rfl⟩
    have hJ' : D.toDomSeq.sc u = j + 1 := by omega
    have hJ : j + 1 ≤ S.k := by omega
    have hij : i ≤ j + 1 := by omega
    rw [hJ'] at hP
    have hne : ¬ (S.cells (j + 1) hJ).cubeOf u' = (S.cells (j + 1) hJ).cubeOf u := fun h₁ ↦ by
      have h₂ := (D.le_sc_iff_of_cubeOf_eq hJ h₁).2 hJ'.ge
      omega
    obtain ⟨p, hp₀⟩ : ∃ p : Site (S.cellNum (j + 1)), p = (S.cells (j + 1) hJ).cubeOf u := ⟨_, rfl⟩
    have hp : (S.cells (j + 1) hJ).cubeOf u' = p + unit (S.cellNum (j + 1)) μ := by
      rw [hp₀]; exact (hcube (j + 1) hij hJ).resolve_left hne
    have hup := two_mul_dinf_centre_cubeOf_lt (S := S) hJ u
    have hup' := two_mul_dinf_centre_cubeOf_lt (S := S) hJ u'
    rw [← hp₀] at hup
    rw [hp] at hup'
    have hi' := hpow hij
    have hpp := hpow (Nat.le_succ (j + 1))
    rw [Nat.succ_eq_add_one] at hpp
    have hbc : bc D.toDomSeq u = (S.cells (j + 1) hJ).centre p := by
      rw [D.bc_eq_centre_of_sc_eq hJ' hJ, hp₀]
    have hc₁ : D.IsLayerChain P (2 * S.L) ((S.cells (j + 1) hJ).centre (p + unit (S.cellNum (j + 1)) μ)) (bc D.toDomSeq u') := by
      have h₁ := D.isLayerChain_centre_bc (P := P) hj.symm hJ (fun w hw ↦ ?_)
      · rw [hp] at h₁; exact h₁
      · rw [hp] at hw
        have h₁ := Blocks.dinf_triangle w ((S.cells (j + 1) hJ).centre (p + unit (S.cellNum (j + 1)) μ)) u'
        have h₂ := Blocks.dinf_triangle w u' u
        rw [Blocks.dinf_comm ((S.cells (j + 1) hJ).centre (p + unit (S.cellNum (j + 1)) μ)) u'] at h₁
        rw [Blocks.dinf_comm u' u] at h₂
        have h₃ := Blocks.dinf_comm u w
        refine ⟨hP w (by omega), ?_⟩
        have h₄ := hnear (w := w) (v := u) (c := u) hJ' (by omega) (by omega)
        omega
    have hlink : D.IsLayerLink P (bc D.toDomSeq u) ((S.cells (j + 1) hJ).centre (p + unit (S.cellNum (j + 1)) μ)) := by
      refine ⟨?_, hP _ ?_, j + 1, hJ, (μ, p), D.mem_layerBonds_of_sc ?_ ?_ ?_, Or.inl ⟨hbc, rfl⟩⟩
      · rw [hbc]; exact hP _ (by omega)
      · have h₁ := Blocks.dinf_triangle u u' ((S.cells (j + 1) hJ).centre (p + unit (S.cellNum (j + 1)) μ))
        omega
      · rw [← hbc, hcb, hJ']
      · by_contra hc
        have h₁ := (D.le_sc_iff_of_cubeOf_eq hJ
          (((S.cells (j + 1) hJ).cubeOf_centre (p + unit (S.cellNum (j + 1)) μ)).trans hp.symm)).1 (by omega)
        omega
      · left; rw [← hbc, hcb, hJ']
    exact ((IsLayerChain.of_link hlink).trans hc₁).mono_length (by omega)

/-- **The points of the blocks of two sites near one another are joined by a bounded number of bonds of the
layers**: for `|z - v|_∞ ≤ K L^{j(z)}` by at most `4(KL + 1)(2L + 1)` bonds, all of whose ends are within
`(K + 2 + 3L²) L^{j(z)}` of `z`. -/
theorem isLayerChain_bc_of_dinf_le {K : ℕ} (hRM : (K + 2) * S.L ≤ R * S.L ^ e) {z v : Site S.size}
    (h : dinf z v ≤ K * S.L ^ D.toDomSeq.sc z)
    (hP : ∀ w, dinf z w ≤ (K + 2 + 3 * S.L ^ 2) * S.L ^ D.toDomSeq.sc z → P w) :
    D.IsLayerChain P (4 * (K * S.L + 1) * (2 * S.L + 1)) (bc D.toDomSeq z) (bc D.toDomSeq v) := by
  have hL := S.L_pos
  have hRM₂ : K + 2 ≤ R * S.L ^ e := (Nat.le_mul_of_pos_right _ hL).trans hRM
  have hRM₃ : 2 * S.L ≤ R * S.L ^ e := (Nat.mul_le_mul_right S.L (Nat.le_add_left 2 K)).trans hRM
  obtain ⟨j, hj⟩ : ∃ j, j = D.toDomSeq.sc z := ⟨_, rfl⟩
  have hjk : j ≤ S.k := by rw [hj]; exact D.toDomSeq.sc_le z
  have hik : j - 1 ≤ S.k := (Nat.sub_le j 1).trans hjk
  have hpi : S.L ^ (j - 1) ≤ S.L ^ j := Nat.pow_le_pow_right hL (Nat.sub_le j 1)
  have hpj : S.L ^ j ≤ S.L * S.L ^ (j - 1) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right hL (by omega)
  have hLi : 0 < S.L ^ (j - 1) := pow_pos hL _
  rw [← hj] at h hP
  -- the scales near `z`
  have hnear (w : Site S.size) (hw : dinf z w ≤ (K + 2) * S.L ^ j) :
      j - 1 ≤ D.toDomSeq.sc w ∧ D.toDomSeq.sc w ≤ j + 1 := by
    constructor
    · have h₁ : D.toDomSeq.sc z ≤ D.toDomSeq.sc w + 1 := by
        refine D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred ?_
        rw [← hj, D.toDomSeq_RM, Blocks.dinf_comm]
        have h₂ : (K + 2) * S.L ^ j ≤ R * S.L ^ e * S.L ^ (j - 1) :=
          (Nat.mul_le_mul_left (K + 2) hpj).trans
            ((mul_assoc _ _ _).symm.trans_le (Nat.mul_le_mul_right _ hRM))
        exact_mod_cast hw.trans h₂
      omega
    · have h₁ : D.toDomSeq.sc w ≤ D.toDomSeq.sc z + 1 := by
        refine D.toDomSeq.sc_le_succ_of_dinf_le (by rw [D.toDomSeq_RM]; positivity) ?_
        rw [← hj, D.toDomSeq_RM]
        exact_mod_cast hw.trans (Nat.mul_le_mul_right (S.L ^ j) hRM₂)
      omega
  obtain ⟨a, ha⟩ : ∃ a : Site (S.cellNum (j - 1)), a = (S.cells (j - 1) hik).cubeOf z := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Site (S.cellNum (j - 1)), b = (S.cells (j - 1) hik).cubeOf v := ⟨_, rfl⟩
  have hza := two_mul_dinf_centre_cubeOf_lt (S := S) hik z
  have hvb := two_mul_dinf_centre_cubeOf_lt (S := S) hik v
  rw [← ha] at hza
  rw [← hb] at hvb
  have hba : S.L ^ (j - 1) * dinf b a ≤ K * S.L ^ j + S.L ^ (j - 1) := by
    have h₀ : dinf ((S.cells (j - 1) hik).centre b) ((S.cells (j - 1) hik).centre a) =
        S.L ^ (j - 1) * dinf b a := Scales.dinf_centre_cells hik b a
    rw [← h₀]
    have h₁ := Blocks.dinf_triangle ((S.cells (j - 1) hik).centre b) v ((S.cells (j - 1) hik).centre a)
    have h₂ := Blocks.dinf_triangle v z ((S.cells (j - 1) hik).centre a)
    rw [Blocks.dinf_comm ((S.cells (j - 1) hik).centre b) v] at h₁
    rw [Blocks.dinf_comm v z] at h₂
    omega
  have hba' : dinf b a ≤ K * S.L + 1 := by
    refine Nat.le_of_mul_le_mul_left ?_ hLi
    refine hba.trans ?_
    have h₁ := Nat.mul_le_mul_left K hpj
    calc K * S.L ^ j + S.L ^ (j - 1) ≤ K * (S.L * S.L ^ (j - 1)) + S.L ^ (j - 1) := by omega
      _ = S.L ^ (j - 1) * (K * S.L + 1) := by ring
  have hlen : d1 a b ≤ 4 * (K * S.L + 1) := by
    have h₁ := Blocks.d1_le_four_dinf a b
    rw [Blocks.dinf_comm] at h₁
    omega
  have hmid (y : Site (S.cellNum (j - 1))) (hy : dinf y a ≤ dinf b a) :
      dinf z ((S.cells (j - 1) hik).centre y) ≤ (K + 2) * S.L ^ j := by
    have h₁ := Blocks.dinf_triangle z ((S.cells (j - 1) hik).centre a) ((S.cells (j - 1) hik).centre y)
    have h₀ : dinf ((S.cells (j - 1) hik).centre a) ((S.cells (j - 1) hik).centre y) =
        S.L ^ (j - 1) * dinf a y := Scales.dinf_centre_cells hik a y
    rw [h₀, Blocks.dinf_comm a y] at h₁
    have h₂ := (Nat.mul_le_mul_left (S.L ^ (j - 1)) hy).trans hba
    have h₃ : (K + 2) * S.L ^ j = K * S.L ^ j + 2 * S.L ^ j := by ring
    omega
  have hpath := IsLayerChain.of_bondPathIn (D := D) (P := P) (l := 2 * S.L + 1)
    (f := fun y ↦ bc D.toDomSeq ((S.cells (j - 1) hik).centre y)) (fun y μ hy hy' ↦ ?_) (bondPathIn_dinf a b)
  · have h₁ : bc D.toDomSeq ((S.cells (j - 1) hik).centre a) = bc D.toDomSeq z := by
      rw [ha]; exact D.bc_centre_cubeOf (n := j - 1) (x := z) (by omega)
    have h₂ : bc D.toDomSeq ((S.cells (j - 1) hik).centre b) = bc D.toDomSeq v := by
      rw [hb]
      refine D.bc_centre_cubeOf (n := j - 1) (x := v) (hnear v (h.trans ?_)).1
      exact Nat.mul_le_mul_right _ (Nat.le_add_right K 2)
    simp only [h₁, h₂] at hpath
    exact hpath.mono_length (Nat.mul_le_mul_right _ hlen)
  · have h₁ := hmid y hy
    have h₂ := hmid _ hy'
    refine D.isLayerChain_bc_of_bond hRM₃ hik y μ (hnear _ h₁).1 (hnear _ h₂).1 (fun w hw ↦ hP w ?_)
    have h₃ : S.L ^ (D.toDomSeq.sc ((S.cells (j - 1) hik).centre y) + 1) ≤ S.L ^ (j + 2) :=
      Nat.pow_le_pow_right hL (by have := (hnear _ h₁).2; omega)
    have h₄ : S.L ^ (j + 2) = S.L ^ 2 * S.L ^ j := by rw [pow_add]; ring
    have h₅ := Blocks.dinf_triangle z ((S.cells (j - 1) hik).centre y) w
    calc dinf z w ≤ (K + 2) * S.L ^ j + 3 * (S.L ^ 2 * S.L ^ j) := by omega
      _ = (K + 2 + 3 * S.L ^ 2) * S.L ^ j := by ring

end CoreLean.WilsonLoop.DomainSeq

end
