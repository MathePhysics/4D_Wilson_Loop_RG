module

public import CoreLean.GridIdxIso
public import CoreLean.StepActGeom
public import CoreLean.GridCubes
public import CoreLean.GridCellBase

@[expose] public section

/-! # The cubes of `π_n` and `π_{n+1}` under a grid map

BALABAN_CORE.tex, `def:grid-maps` and the proof of `prop:activity-locality`: a grid map of `X` carries the cubes of `π_i`,
`i ≤ n + 1`, with their centres in `X`, and the cube of `π_{n+1}` which contains a cube of `π_n`; so it carries the
operation `Z_0 ↦ Z'_0`.
* `cubeS τ i`: the cubes of `π_i` with their centres in `X`; `cubeφ`, `cubeψ`: the map of the indices and its inverse;
* `cubeIso`: they are an `IdxIso`; `K_cubeφ`, `prime_cubeφ`, `coarseSet_cubeφ`. -/

open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices SequenceAverages LatticePaths Contracted Contracted.Grid RetainedSmallField WalkFamilies

variable {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))}

section Ref

variable {P N₀ d : ℕ}

/-- The reference site from any integer representatives of the index. -/
lemma refSite_int {L m i : ℕ} [NeZero P] (hP : P * L ^ (m + i) = N₀) {c : Fin 4 → ZMod P} {v : Fin 4 → ℤ}
    (hv : ∀ ν, ((v ν : ℤ) : ZMod P) = c ν) :
    refSite (N := N₀) L m i c = fun ν => ((v ν * (L ^ (m + i) : ℕ) : ℤ) : ZMod N₀) := by
  funext ν
  have h1 : (((c ν).val : ℤ) : ZMod P) = ((v ν : ℤ) : ZMod P) := by rw [hv, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).1 h1
  have h2 : v ν * (L ^ (m + i) : ℕ) = ((c ν).val * L ^ (m + i) : ℕ) + (N₀ : ℤ) * t := by
    have : v ν = (c ν).val + P * t := by linear_combination ht
    rw [this, ← hP]; push_cast; ring
  show (((c ν).val * L ^ (m + i) : ℕ) : ZMod N₀) = _
  rw [h2]; push_cast; simp

/-- The reference site determines the index. -/
lemma refSite_inj {L m i : ℕ} [NeZero P] (hL : 0 < L) (hP : P * L ^ (m + i) = N₀) {c e : Fin 4 → ZMod P}
    (h : refSite (N := N₀) L m i c = refSite L m i e) : c = e := by
  funext ν
  have h1 : (((c ν).val * L ^ (m + i) : ℕ) : ZMod N₀) = (((e ν).val * L ^ (m + i) : ℕ) : ZMod N₀) := congrFun h ν
  have hd : 0 < L ^ (m + i) := pow_pos hL _
  have h2 : ∀ x : ZMod P, x.val * L ^ (m + i) < N₀ := fun x => by
    rw [← hP]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) hd
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  rw [Nat.mod_eq_of_lt (h2 _), Nat.mod_eq_of_lt (h2 _)] at h3
  exact ZMod.val_injective P (Nat.eq_of_mul_eq_mul_right hd h3)

/-- The reference site of the cube at the offset `δ`. -/
lemma refSite_add {L m i : ℕ} [NeZero P] (hP : P * L ^ (m + i) = N₀) (c : Fin 4 → ZMod P) (δ : Fin 4 → ℤ) :
    refSite (N := N₀) L m i (c + fun ν => ((δ ν : ℤ) : ZMod P)) = ofs (refSite L m i c) fun ν => δ ν * (L ^ (m + i) : ℕ) := by
  rw [refSite_int hP (v := fun ν => (c ν).val + δ ν) fun ν => by simp]
  funext ν
  show _ = (((c ν).val * L ^ (m + i) : ℕ) : ZMod N₀) + ((δ ν * (L ^ (m + i) : ℕ) : ℤ) : ZMod N₀)
  push_cast; ring

end Ref

/-- `N₀ = #π_i^{1/4}·L^{m_M+i}`. -/
lemma scaleCells_mul (S : SeqDom) {i : ℕ} (hi : i ≤ S.k) : scaleCells S i * S.L ^ (S.mM + i) = SequenceAverages.N0 S := by
  have := S.mM_le
  rw [SequenceAverages.N0_eq, scaleCells, mul_assoc, ← pow_add]
  exact congrArg (fun e : ℕ => 2 * S.L ^ e) (by omega)

variable (τ : GridMap S S' n X)

/-- The cubes of `π_i` with their centres in `X`. -/
def cubeS (S : SeqDom) (X : Set (Site (SequenceAverages.N0 S))) (i : ℕ) : Finset (scaleGrid S i).Idx :=
  Finset.univ.filter fun c => refSite (N := SequenceAverages.N0 S) S.L S.mM i c ∈ X

/-- The image of a cube of `π_i`. -/
def cubeφ (i : ℕ) (c : (scaleGrid S i).Idx) : (scaleGrid S' i).Idx := τ.cubeIdx S.mM i c

/-- The cube of `π_i` in `X` with the given image. -/
def cubeψ (i : ℕ) : (scaleGrid S' i).Idx → (scaleGrid S i).Idx := Function.invFunOn (cubeφ τ i) (cubeS S X i)

variable (hk : S'.k = S.k) (hL : S'.L = S.L) (hM : S'.mM = S.mM) (hnk : n + 1 ≤ S.k)
  (hw : 10 * S.L ^ S.mM < S.L ^ S.mT) (hw' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT)

/-- `10L^{m_M+i} < N₀`. -/
lemma side_lt_N0 (S : SeqDom) (hw : 10 * S.L ^ S.mM < S.L ^ S.mT) {i : ℕ} (hi : i ≤ S.k) :
    10 * S.L ^ (S.mM + i) < SequenceAverages.N0 S := by
  have h1 : S.L ^ i ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos hi
  have h2 : 0 < S.L ^ S.k := pow_pos S.Lpos _
  rw [SequenceAverages.N0_eq, pow_add, pow_add]
  calc 10 * (S.L ^ S.mM * S.L ^ i) ≤ 10 * S.L ^ S.mM * S.L ^ S.k := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_left _ h1
    _ < S.L ^ S.mT * S.L ^ S.k := Nat.mul_lt_mul_of_pos_right hw h2
    _ ≤ 2 * (S.L ^ S.mT * S.L ^ S.k) := by omega

include hk hL hM hnk in
lemma ref_cubeφ {i : ℕ} (hi : i ≤ n + 1) {c : (scaleGrid S i).Idx} (hc : c ∈ cubeS S X i) :
    refSite (N := SequenceAverages.N0 S') S.L S.mM i (cubeφ τ i c) = τ.map (refSite S.L S.mM i c) := by
  have h1 := scaleCells_mul S (i := i) (by omega)
  have h2 := scaleCells_mul S' (i := i) (by omega)
  rw [hL, hM] at h2
  haveI : NeZero (scaleCells S' i) := (scaleGrid S' i).hn
  exact τ.refSite_cubeIdx c (by omega) ⟨_, by rw [← h1, mul_comm]⟩ h2 (Finset.mem_filter.1 hc).2

include hk hL hM hnk in
lemma cubeφ_injOn {i : ℕ} (hi : i ≤ n + 1) : Set.InjOn (cubeφ τ i) (cubeS S X i) := fun c hc d hd e => by
  have h1 := ref_cubeφ τ hk hL hM hnk hi (Finset.mem_coe.1 hc)
  rw [e, ref_cubeφ τ hk hL hM hnk hi (Finset.mem_coe.1 hd)] at h1
  haveI : NeZero (scaleCells S i) := (scaleGrid S i).hn
  exact refSite_inj S.Lpos (scaleCells_mul S (by omega))
    (τ.injOn (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2 h1.symm)

include hk hL hM hnk hw hw' in
/-- **The cubes at the offset `w` in units of the cubes of `π_j`**, `|w| ≤ L^{e}`, `j + e ≤ n + 1`: the images are at the permuted offset, and
conversely. The cubes `c` of `π_i` and `D` of `π_j`. -/
lemma ref_ofs_iff {i j : ℕ} (hi : i ≤ n + 1) (hj : j ≤ n + 1) {c : (scaleGrid S i).Idx} (hc : c ∈ cubeS S X i)
    {D : (scaleGrid S j).Idx} (hD : D ∈ cubeS S X j) {w : Fin 4 → ℤ} (hwb : ∀ ν, |w ν| ≤ (S.L ^ (S.mM + (n + 1)) : ℕ)) :
    refSite (N := SequenceAverages.N0 S') S.L S.mM i (cubeφ τ i c) = ofs (refSite S.L S.mM j (cubeφ τ j D)) (w ∘ τ.σ.symm) ↔
      refSite (N := SequenceAverages.N0 S) S.L S.mM i c = ofs (refSite S.L S.mM j D) w := by
  rw [ref_cubeφ τ hk hL hM hnk hi hc, ref_cubeφ τ hk hL hM hnk hj hD]
  have h1 := side_lt_N0 S hw hnk
  have h2 := side_lt_N0 S' hw' (i := n + 1) (by omega)
  rw [hL, hM] at h2
  have h3 : ∀ ν, 2 * |w ν| < (SequenceAverages.N0 S : ℤ) := fun ν => by have := hwb ν; omega
  have h4 : ∀ ν, 2 * |w ν| < (SequenceAverages.N0 S' : ℤ) := fun ν => by have := hwb ν; omega
  have hcX := (Finset.mem_filter.1 hc).2
  have hDX := (Finset.mem_filter.1 hD).2
  constructor
  · intro e
    have h5 := (τ.ofs_mem_image_iff subset_rfl hDX h3 h4).1 (e ▸ Set.mem_image_of_mem _ hcX)
    exact τ.injOn hcX h5 (e.trans (τ.map_ofs hDX h5 h3 h4).symm)
  · intro e
    rw [e]
    exact τ.map_ofs hDX (e ▸ hcX) h3 h4

/-- The images of the cubes in `X`. -/
def cubeS' (i : ℕ) : Finset (scaleGrid S' i).Idx := (cubeS S X i).image (cubeφ τ i)

include hk hL hM hnk hw hw' in
/-- **A grid map of `X` carries the cubes of `π_i`, `i ≤ n + 1`, in `X`**, with the offsets of touching cubes. -/
theorem cubeIso {i : ℕ} (hi : i ≤ n + 1) :
    IdxIso (scaleGrid S i) (scaleGrid S' i) (cubeφ τ i) (cubeψ τ i) (cubeS S X i) (cubeS' τ i) := by
  haveI h0 : NeZero (scaleCells S i) := (scaleGrid S i).hn
  haveI h0' : NeZero (scaleCells S' i) := (scaleGrid S' i).hn
  have hP := scaleCells_mul S (i := i) (by omega)
  have hP' := scaleCells_mul S' (i := i) (by omega)
  rw [hL, hM] at hP'
  have hli : ∀ c ∈ cubeS S X i, cubeψ τ i (cubeφ τ i c) = c := fun c hc =>
    (cubeφ_injOn τ hk hL hM hnk hi).leftInvOn_invFunOn (Finset.mem_coe.2 hc)
  have hst : ∀ c ∈ cubeS S X i, ∀ e ∈ cubeS S X i, ∀ δ : Fin 4 → ℤ, (∀ ν, |δ ν| ≤ 1) →
      (cubeφ τ i e = cubeφ τ i c + ofz (scaleGrid S' i) (δ ∘ τ.σ.symm) ↔ e = c + ofz (scaleGrid S i) δ) := fun c hc e he δ hδ => by
    have hb : ∀ ν, |δ ν * ((S.L ^ (S.mM + i) : ℕ) : ℤ)| ≤ (S.L ^ (S.mM + (n + 1)) : ℕ) := fun ν => by
      have h1 : S.L ^ (S.mM + i) ≤ S.L ^ (S.mM + (n + 1)) := Nat.pow_le_pow_right S.Lpos (by omega)
      rw [abs_mul, Nat.abs_cast]
      calc |δ ν| * ((S.L ^ (S.mM + i) : ℕ) : ℤ) ≤ 1 * ((S.L ^ (S.mM + i) : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (hδ ν) (Int.natCast_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact_mod_cast h1
    have h1 := ref_ofs_iff τ hk hL hM hnk hw hw' hi hi he hc hb
    constructor
    · intro h2
      refine refSite_inj S.Lpos hP (Eq.trans (h1.1 ?_) (refSite_add hP c δ).symm)
      rw [h2]; exact refSite_add hP' _ (δ ∘ τ.σ.symm)
    · intro h2
      refine refSite_inj S.Lpos hP' (Eq.trans (h1.2 ?_) (refSite_add hP' _ (δ ∘ τ.σ.symm)).symm)
      rw [h2]; exact refSite_add hP c δ
  refine ⟨fun c hc => Finset.mem_image_of_mem _ hc, fun c' hc' => ?_, hli, fun c' hc' => ?_,
    τ.σ, fun c hc δ hδ hcδ => (hst c hc _ hcδ δ hδ).2 rfl, fun c' hc' δ hδ hcδ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    rwa [hli c hc]
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    rw [hli c hc]
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨e, he, h1⟩ := Finset.mem_image.1 hcδ
    rw [← h1, hli e he, hli c hc]
    refine (hst c hc e he (δ ∘ τ.σ) fun ν => hδ _).1 (h1.trans ?_)
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- **The cube of `π_{n+1}` which contains a cube of `π_n`**, by the reference sites. -/
lemma K_eq_iff (S : SeqDom) (hnk : n + 1 ≤ S.k) (c : (scaleGrid S n).Idx) (D : (scaleGrid S (n + 1)).Idx) :
    K (scaleCells_succ S hnk) c = D ↔ ∃ r : Fin 4 → ℤ, (∀ ν, |r ν| ≤ hS S) ∧
      refSite (N := SequenceAverages.N0 S) S.L S.mM n c =
        ofs (refSite S.L S.mM (n + 1) D) fun ν => r ν * (S.L ^ (S.mM + n) : ℕ) := by
  haveI h0 : NeZero (scaleCells S n) := (scaleGrid S n).hn
  haveI h1 : NeZero (scaleCells S (n + 1)) := (scaleGrid S (n + 1)).hn
  have hP := scaleCells_mul S (i := n) (by omega)
  have hP1 := scaleCells_mul S hnk
  -- the site at the offset `r` of the centre of `D`
  have key : ∀ (v r : Fin 4 → ℤ), (∀ ν, ((v ν : ℤ) : ZMod (scaleCells S (n + 1))) = D ν) →
      ofs (refSite (N := SequenceAverages.N0 S) S.L S.mM (n + 1) D) (fun ν => r ν * (S.L ^ (S.mM + n) : ℕ)) =
        refSite S.L S.mM n (fun ν => ((((2 * hS S + 1 : ℕ) : ℤ) * v ν + r ν : ℤ) : ZMod (scaleCells S n))) := fun v r hv => by
    have a1 : refSite (N := SequenceAverages.N0 S) S.L S.mM (n + 1) D =
        fun ν => ((v ν * (S.L ^ (S.mM + (n + 1)) : ℕ) : ℤ) : ZMod (SequenceAverages.N0 S)) := refSite_int hP1 hv
    rw [a1, refSite_int hP (v := fun ν => ((2 * hS S + 1 : ℕ) : ℤ) * v ν + r ν) fun ν => rfl]
    funext ν
    show ((v ν * (S.L ^ (S.mM + (n + 1)) : ℕ) : ℤ) : ZMod (SequenceAverages.N0 S)) +
      ((r ν * (S.L ^ (S.mM + n) : ℕ) : ℤ) : ZMod (SequenceAverages.N0 S)) = _
    rw [← SequenceAverages.L_eq S, ← add_assoc, pow_succ]
    push_cast; ring
  constructor
  · rintro rfl
    refine ⟨fun ν => (c ν).val - ((2 * hS S + 1 : ℕ) : ℤ) * Kz (hS S) (c ν).val, fun ν => Kz_spec _, ?_⟩
    rw [key (fun ν => Kz (hS S) (c ν).val) _ fun ν => rfl]
    refine congrArg _ (funext fun ν => ?_)
    rw [add_sub_cancel, Int.cast_natCast]
    exact (ZMod.natCast_zmod_val (n := scaleCells S n) (c ν)).symm
  · rintro ⟨r, hr, e⟩
    have hD : ∀ ν, (((D ν).val : ℤ) : ZMod (scaleCells S (n + 1))) = D ν := fun ν => by
      rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val (n := scaleCells S (n + 1)) (D ν)
    rw [key (fun ν => (D ν).val) r hD] at e
    have e1 := refSite_inj S.Lpos hP e
    funext ν
    have h2 := K_int (hn := scaleCells_succ S hnk) (c := c) (ν := ν) (congrFun e1 ν).symm
    rw [h2, show ((2 * hS S + 1 : ℕ) : ℤ) * ((D ν).val : ℤ) + r ν = r ν + ((2 * hS S + 1 : ℕ) : ℤ) * (D ν).val by ring, Kz_add_mul,
      show Kz (hS S) (r ν) = 0 from Int.ediv_eq_zero_of_lt (by have := abs_le.1 (hr ν); omega)
        (by have := abs_le.1 (hr ν); push_cast; omega), zero_add]
    exact hD ν

include hk hL hM hw hw' in
/-- **The cube of `π_{n+1}` which contains the image of a cube of `π_n`** is the image of that which contains the cube. -/
theorem K_cubeφ {c : (scaleGrid S n).Idx} (hc : c ∈ cubeS S X n) (hnk' : n + 1 ≤ S'.k)
    (hKc : K (scaleCells_succ S hnk) c ∈ cubeS S X (n + 1)) :
    K (scaleCells_succ S' hnk') (cubeφ τ n c) = cubeφ τ (n + 1) (K (scaleCells_succ S hnk) c) := by
  obtain ⟨r, hr, e⟩ := (K_eq_iff S hnk c _).1 rfl
  have hh : hS S' = hS S := by have h1 := SequenceAverages.L_eq S; have h2 := SequenceAverages.L_eq S'; omega
  refine (K_eq_iff S' hnk' _ _).2 ⟨r ∘ τ.σ.symm, by rw [hh]; exact fun ν => hr _, ?_⟩
  rw [hL, hM]
  refine (ref_ofs_iff τ hk hL hM hnk hw hw' (Nat.le_succ n) le_rfl hc hKc fun ν => ?_).2 e
  have h1 : |r ν| ≤ (S.L : ℤ) := (hr ν).trans (by have := SequenceAverages.L_eq S; omega)
  rw [abs_mul, Nat.abs_cast, ← add_assoc, pow_succ, mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

include hk hL hM hw hw' in
/-- **The operation `Y ↦ Y'`** is carried. -/
theorem prime_cubeφ {Y : Finset (scaleGrid S n).Idx} (hY : tilde Y ⊆ cubeS S X n) (hnk' : n + 1 ≤ S'.k)
    (hY' : prime (scaleCells_succ S hnk) Y ⊆ cubeS S X (n + 1)) :
    prime (scaleCells_succ S' hnk') (Y.image (cubeφ τ n)) = (prime (scaleCells_succ S hnk) Y).image (cubeφ τ (n + 1)) := by
  have h := cubeIso τ hk hL hM hnk hw hw' (Nat.le_succ n)
  unfold prime
  rw [h.tilde_image hY]
  refine (Finset.image_image ..).trans (Eq.trans ?_ (Finset.image_image (s := Contracted.Grid.tilde Y)
    (f := K (scaleCells_succ S hnk)) (g := cubeφ τ (n + 1))).symm)
  exact Finset.image_congr fun c hc => K_cubeφ τ hk hL hM hnk hw hw' (hY hc) hnk' (hY' (Finset.mem_image_of_mem _ hc))

include hk hL hM hw hw' in
/-- **The operation `Z_0 ↦ Z'_0`** (`def:fluctuation-activities`) is carried. -/
theorem coarseSet_cubeφ {Y : Finset (scaleGrid S n).Idx} (hY : tilde (tilde (tilde Y)) ⊆ cubeS S X n) (hnk' : n + 1 ≤ S'.k)
    (hY' : coarseSet S hnk Y ⊆ cubeS S X (n + 1)) :
    coarseSet S' hnk' (Y.image (cubeφ τ n)) = (coarseSet S hnk Y).image (cubeφ τ (n + 1)) := by
  have h := cubeIso τ hk hL hM hnk hw hw' (Nat.le_succ n)
  unfold coarseSet
  rw [h.tilde_image ((subset_tilde _).trans ((subset_tilde _).trans hY)), h.tilde_image ((subset_tilde _).trans hY)]
  exact prime_cubeφ τ hk hL hM hnk hw hw' hY hnk' hY'

end GridMaps
end CoreLean
