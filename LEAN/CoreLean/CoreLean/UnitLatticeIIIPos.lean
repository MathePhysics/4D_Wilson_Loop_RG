module

public import CoreLean.UnitLatticeIIIHolo
public import CoreLean.RetainedUnitLatticeDecay
public import CoreLean.RetainedStraddlingRegularity
public import CoreLean.BlockFormLayerBump

@[expose] public section

/-! # The proof of `thm:unit-lattice`(iii): positivity at the pairs (S5)

BALABAN_CORE.tex, l. 7925: "For a pair of the size `s ≤ a₉`, the lemma of Schwarz, applied to the kernel at
`(tA', J(U_{n+1}) + t(𝐉 − J(U_{n+1})))` for `|t| < Ka₉/s`, gives `‖(𝒦' − 𝒦₀)(b, b')‖ ≤ 2B₇(s/(Ka₉))e^{−δ₃|b₋ − b'₋|/a_n}`
… By the test of Schur the operator `𝒦' − 𝒦₀` has a norm of at most `2C(δ₃)B₇/K ≤ ¼γ₀`. Then … `re⟨B̃, 𝒦'B̃⟩ ≥ ¾γ₀‖B̃‖²`
by (i)".

This module gives:
* the background: a real coordinate setting `σ₀` with `c' = 𝖼(𝒪)`, `b' = 𝖻(𝒪)`, `V^{ref} = Mⁿ(U)` (`bgSetting`), at
  which `GamR_coercive_final` (the positivity (i)) applies, and the identity of the kernel `GamV` at the background
  with `GamC σ₀` through an equivalence of the index sets (`GamV_eq_GamC_of`, `idxOEquiv`);
* the transfer of the coercivity along the equivalence (`coercive_submatrix`). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The real coordinate setting at the background -/

section Background

variable [NeZero N] {G : GaugeGroup N}

/-- A site of `T^{(n)}` whose block lies in `Ω_n` lies in `Ω_n`: the block contains the fine site at the point. -/
lemma levelPoint_mem_of_blockN (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {z : Site (nn (hS S) S.mT S.k n)}
    (hz : blockN S n z ⊆ S.ef ⁻¹' S.Ω n) : levelPoint S n z ∈ S.Ω n := by
  have hT : levelPoint S n z ∈ S.TL 0 := SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hn z)
  have he := BlockFormDirichlet.LayerBump.ef_crd0 S hT
  have hx : crd S 0 (levelPoint S n z) ∈ blockN S n z := by
    show dist (S.ef (crd S 0 (levelPoint S n z))) (levelPoint S n z) ≤ sp S.L S.k n / 2
    rw [he, dist_self]
    exact (half_pos (Lattices.sp_pos (k := S.k) S.Lpos n)).le
  have h := hz hx
  rw [Set.mem_preimage, he] at h
  exact h

/-- **`Mⁿ(U)` is a gauge field on `bOext`**: on `𝖻(𝒪)` (an end in `Ω_{n+1} ⊆ Ω_n`) and on the bonds of the blocks
`B¹(c)`, `c ∈ 𝖼(𝒪)` (within `(3h + 1)a_n` of `c₋`), by `averaged_mem_G_near`, for a background which is regular near `Ω_{n+1}`. -/
lemma averaged_mem_G_bOext (S : SeqDom) (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {ε α₀ : ℝ} {n : ℕ}
    {W : Set (Site (SequenceAverages.N0 S))} (hRegional : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε)
    (hU : RegularNear hG S n W U α₀) (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    (hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hn : n < S.k) {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hb : b ∈ bOext S n) : RetainedGauge.averaged S U n b.1 b.2 ∈ G.carrier := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have h1 : (1 : ℝ) ≤ hS S := by
    exact_mod_cast (by have := S.three_le_L; have := SequenceAverages.L_eq S; omega : 1 ≤ hS S)
  have h2 := mul_le_mul_of_nonneg_right h1 hsp.le
  have hspL : sp S.L S.k (n + 1) = (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
    have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast SequenceAverages.L_eq S
    unfold sp; rw [pow_succ, ← hL]; ring
  rcases hb with hb | ⟨c, hc, hbc⟩
  · rcases hb with hb | hb
    · exact averaged_mem_G_near hG hU hRegional hα₀ hαε hRM5 hn _ _ hb (by
        rw [dist_self, hspL]; linarith only [h2, hsp])
    · have h3 := dist_step_le S n b.1 (RetainedGauge.levelPoint S n b.2)
      rw [← RetainedInteriorStraddling.levelPoint_step S hn.le b.2 b.1] at h3
      exact averaged_mem_G_near hG hU hRegional hα₀ hαε hRM5 hn _ _ hb (by rw [hspL]; linarith only [h2, h3, hsp])
  · obtain ⟨Y, hY, hdY⟩ := cO_near S hn hc
    have hrep : ∀ σ, |((rep (cm (hS S) S.mT S.k n c) (hS S) b.2 σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 1 := fun σ => by
      obtain ⟨h1, h2⟩ := rep_bounds_of_inBc hbc.1 σ
      rw [abs_le]
      constructor
      · have : -(3 * (hS S : ℤ) + 1) ≤ rep (cm (hS S) S.mT S.k n c) (hS S) b.2 σ := by omega
        exact_mod_cast this
      · exact_mod_cast h2
    have h3 := dist_ofs_le S hn.le (cm (hS S) S.mT S.k n c) _ (by positivity) hrep
    rw [StraightExtension.ofs_rep] at h3
    have h4 := dist_triangle (RetainedGauge.levelPoint S n b.2) (RetainedGauge.levelPoint S n (cm (hS S) S.mT S.k n c)) Y
    have h5 : dist (RetainedGauge.levelPoint S n (cm (hS S) S.mT S.k n c)) Y ≤ (2 * (hS S : ℝ) + 1) * sp S.L S.k n := hdY
    exact averaged_mem_G_near hG hU hRegional hα₀ hαε hRM5 hn _ _ hY (by
      rw [hspL]; linarith only [h2, h3, h4, h5, hsp])

open Classical in
/-- **The coordinate setting of the step at a configuration `V` of `T^{(n)}`** with `b' = 𝖻(𝒪)`
(`def:coordinate-setting` with the sets of `def:step-setting`): `c' = 𝖼(𝒪)`, the fixed field and `V^{ref}` equal to
`V`, which is a gauge field on `bOext` (the bonds of `𝖻(𝒪)` and of the blocks `B¹(c)`), and `u_c`, `A_c` the data of
bond hypotheses at the bonds of `𝖼(𝒪)`. -/
def bgSetting (S : SeqDom) (n : ℕ) (hn : n < S.k) {rM : ℝ} (V : Config N (nn (hS S) S.mT S.k n))
    (u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN)
    (A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n))
    (H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c))
    (hV : ∀ b ∈ bOext S n, V b.1 b.2 ∈ G.carrier) :
    CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n where
  cset := Finset.univ.filter (· ∈ cO S n)
  bset := Finset.univ.filter (· ∈ bO S n)
  central_mem c hc := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact central_mem_bO S hn c hc
  fixed := V
  fixed_G b hb := by
    obtain ⟨-, c, hc, hbc⟩ := hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact hV b (Or.inr ⟨c, hc, hbc⟩)
  Vref := V
  Vref_fixed _ _ := rfl
  u := u
  A := A
  u_G c hc := (H c (by simpa using hc)).u_G
  u_cm c hc := (H c (by simpa using hc)).u0
  A_lieC c hc := (H c (by simpa using hc)).A_lieC
  A_small c hc := by
    have := (H c (by simpa using hc)).A_small
    rw [Lr_eq_real] at this
    exact this
  gauge_eq c hc := (H c (by simpa using hc)).gauge

section BgSetting

lemma bgSetting_cset {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ} {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    {hV : ∀ b ∈ bOext S n, V b.1 b.2 ∈ G.carrier} (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) :
    c ∈ (bgSetting S n hn V u A H hV).cset ↔ c ∈ cO S n := by
  classical
  unfold bgSetting
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma bgSetting_bset {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ} {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    {hV : ∀ b ∈ bOext S n, V b.1 b.2 ∈ G.carrier} (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) :
    b ∈ (bgSetting S n hn V u A H hV).bset ↔ b ∈ bO S n := by
  classical
  unfold bgSetting
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
lemma bgSetting_cset_eq {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ} {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    {hV : ∀ b ∈ bOext S n, V b.1 b.2 ∈ G.carrier} :
    (bgSetting S n hn V u A H hV).cset = Finset.univ.filter (· ∈ cO S n) := rfl

/-- `b'^* = 𝖻^*(𝒪)` for the setting of the step with `b' = 𝖻(𝒪)`. -/
lemma bgSetting_bStar_iff {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ} {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    {hV : ∀ b ∈ bOext S n, V b.1 b.2 ∈ G.carrier} (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) :
    b ∈ (bgSetting S n hn V u A H hV).bStar ↔ b ∈ bStarO S n := by
  show b ∈ (bgSetting S n hn V u A H hV).bset ∧ b ∉ cb (hS S) S.mT S.k n '' ↑(bgSetting S n hn V u A H hV).cset ↔
    b ∈ bO S n ∧ b ∉ centralBond S n '' cO S n
  rw [bgSetting_bset]
  have e : cb (hS S) S.mT S.k n '' ↑(bgSetting S n hn V u A H hV).cset = centralBond S n '' cO S n := by
    ext b'
    simp only [Set.mem_image, Finset.mem_coe, bgSetting_cset, centralBond]
  rw [e]

/-- **The setting of the step at `V = Mⁿ(U)` is real**: `V` is a gauge field on `b' ∪ f' ⊆ bOext`. -/
lemma bgSetting_isReal {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ} {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    {hV : ∀ b ∈ bOext S n, V b.1 b.2 ∈ G.carrier} : (bgSetting S n hn V u A H hV).IsReal := by
  intro b hb
  rcases hb with hb | ⟨-, c, hc, hbc⟩
  · exact hV b (Or.inl ((bgSetting_bset b).1 hb))
  · exact hV b (Or.inr ⟨c, (bgSetting_cset c).1 hc, hbc⟩)

end BgSetting

/-! ### The kernel at a setting with `c' = 𝖼(𝒪)` is `GamV` -/

section Kernel

variable {S : SeqDom} {n : ℕ} {rM : ℝ}

open Classical in
/-- `h` of a setting with `c' = 𝖼(𝒪)` is `h` at its `V^{ref}`. -/
lemma hmap_eq_hmapV (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hc : σ.cset = Finset.univ.filter (· ∈ cO S n)) (D : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat) :
    σ.hmap D = hmapV S n σ.Vref D := by
  unfold CoordSetting.hmap hmapV CoordSetting.qinv CoordSetting.q
  rw [hc]

open Classical in
/-- The bilinear form of a setting with `c' = 𝖼(𝒪)` is that at its `V^{ref}`. -/
lemma unitBil_eq_unitBilV (hG : G.LieInput) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hc : σ.cset = Finset.univ.filter (· ∈ cO S n)) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBil hG S n ΩD U J σ B B' = unitBilV hG S n ΩD U J σ.Vref B B' := by
  unfold unitBil unitBilV
  rw [hmap_eq_hmapV σ hc]

open Classical in
/-- `C` of a setting with `c' = 𝖼(𝒪)` is `C` at its `V^{ref}`, on the forms concentrated on a bond of
`b'^* ∩ 𝖻^*(𝒪)`. -/
lemma Cmap_deltaB_of (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hc : σ.cset = Finset.univ.filter (· ∈ cO S n)) {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hbσ : b ∈ σ.bStar) (hb : b ∈ bStarO S n) (Z : Mat) :
    σ.Cmap (deltaB b Z) = CmapV S n σ.Vref (deltaB b Z) := by
  simp only [CoordSetting.Cmap, CmapV, restrictStar_deltaB_of_mem _ hbσ, restrictStarV_deltaB hb]
  rw [hmap_eq_hmapV σ hc]
  rfl

variable (hG : G.LieInput)

open Classical in
/-- **The kernel of a setting with `c' = 𝖼(𝒪)` and `𝖻^*(𝒪) ⊆ b'^*` is `GamV` at its `V^{ref}`**, through
`idxOEmb`. -/
theorem GamV_eq_GamC_of (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hc : σ.cset = Finset.univ.filter (· ∈ cO S n)) (hσ : ∀ b ∈ bStarO S n, b ∈ σ.bStar)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U' : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (Λ : Set (Tor (ellT S.L S.mT))) (i j : IdxO hG S n Λ) :
    GamV hG S n ΩD U' J σ.Vref Λ i j =
      GamC hG S n ΩD U' J σ Λ (idxOEmb hG σ hσ Λ i) (idxOEmb hG σ hσ Λ j) := by
  have hi : σ.Cmap (fld hG S n σ Λ (idxOEmb hG σ hσ Λ i)) = CmapV S n σ.Vref (fldO hG S n Λ i) :=
    Cmap_deltaB_of σ hc (hσ _ (mem_bStarO_of_idxO hG i)) (mem_bStarO_of_idxO hG i) _
  have hj : σ.Cmap (fld hG S n σ Λ (idxOEmb hG σ hσ Λ j)) = CmapV S n σ.Vref (fldO hG S n Λ j) :=
    Cmap_deltaB_of σ hc (hσ _ (mem_bStarO_of_idxO hG j)) (mem_bStarO_of_idxO hG j) _
  simp only [GamV, GamC, hi, hj, unitBil_eq_unitBilV hG σ hc]

/-- **The coordinates of `𝖻^*(Λ)` read from the step are those of a setting with `b'^* = 𝖻^*(𝒪)`**. -/
def idxOEquiv (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hiff : ∀ b, b ∈ σ.bStar ↔ b ∈ bStarO S n)
    (Λ : Set (Tor (ellT S.L S.mT))) : IdxO hG S n Λ ≃ Idx hG S n σ Λ where
  toFun := idxOEmb hG σ (fun b hb => (hiff b).2 hb) Λ
  invFun k := (⟨k.1.1, by
    classical
    have hk := k.1.2
    simp only [bStarOL, bStarL, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨(hiff _).1 hk.1, hk.2⟩⟩, k.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NeZero N] in
lemma idxOEquiv_apply (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hiff : ∀ b, b ∈ σ.bStar ↔ b ∈ bStarO S n) (Λ : Set (Tor (ellT S.L S.mT))) (i : IdxO hG S n Λ) :
    idxOEquiv hG σ hiff Λ i = idxOEmb hG σ (fun b hb => (hiff b).2 hb) Λ i := rfl

end Kernel

end Background

/-! ### The coercivity along an equivalence of the index sets -/

/-- **A real quadratic form stays coercive under a relabelling of the coordinates**. -/
lemma coercive_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (Γ : Matrix κ κ ℝ) {γ : ℝ}
    (h : ∀ y : κ → ℝ, γ * ∑ k, y k ^ 2 ≤ y ⬝ᵥ Γ.mulVec y) (x : ι → ℝ) :
    γ * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Γ.submatrix e e).mulVec x := by
  have h1 := h (fun k => x (e.symm k))
  have e1 : ∑ k, x (e.symm k) ^ 2 = ∑ i, x i ^ 2 :=
    (Fintype.sum_equiv e (fun i => x i ^ 2) (fun k => x (e.symm k) ^ 2)
      (fun i => by simp only [Equiv.symm_apply_apply])).symm
  have e2 : (fun k => x (e.symm k)) ⬝ᵥ Γ.mulVec (fun k => x (e.symm k)) =
      x ⬝ᵥ (Γ.submatrix e e).mulVec x := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    refine (Fintype.sum_equiv e _ _ (fun i => ?_)).symm
    simp only [Equiv.symm_apply_apply]
    congr 1
    exact Fintype.sum_equiv e _ _ (fun j => by simp only [Equiv.symm_apply_apply])
  rw [e1, e2] at h1
  exact h1

/-- `GamV` is symmetric (it is the symmetrised form). -/
lemma GamV_symm [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (V : Config N (nn (hS S) S.mT S.k n))
    (Λ : Set (Tor (ellT S.L S.mT))) (i j : IdxO hG S n Λ) :
    GamV hG S n ΩD U J V Λ i j = GamV hG S n ΩD U J V Λ j i := by
  simp only [GamV]
  ring

/-- **(S5, the background) The kernel of the form at the background is coercive** (`thm:unit-lattice`(i)): there are
`M₁, R₁, ϱ` and `γ₀, a > 0`, depending on `L` and `G` only, such that in the setting of a step at a regular `U` with
`Mα₀ ≤ a`, the kernel `GamV` at `(U, J(U))` with `V^{(n)} = Mⁿ(U)` satisfies `re⟨μ, Γμ⟩ ≥ γ₀‖μ‖²` on the complex
functions on `𝖻^*(Λ)`. The real setting of the step with `b' = 𝖻(𝒪)` (`bgSetting`, with the bond hypotheses of
`step_moved_bondHyp` at the pair `(0, J(U))`, `Mⁿ(U)` being a gauge field on `bOext` by `averaged_mem_G_bOext`)
carries the coercivity of `GamR_coercive_final`; its kernel is `GamV` relabelled (`GamV_eq_GamC_of`, `idxOEquiv`),
and the real coercivity of a complex symmetric matrix gives the complex one (`coercive_scalC`). -/
theorem bg_coercive [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) :
    ∃ (M₁ R₁ : ℕ) (ϱ γ₀ a : ℝ), 0 < γ₀ ∧ 0 < a ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a →
    ∀ (Λ : Set (Tor (ellT S.L S.mT))) (μ : L2 (IdxO hG S n Λ) ℂ),
      γ₀ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (scalKerC (GamV hG S n ΩD U
        (current (PairConcrete.aC (oldSeq S n)) hG U) (RetainedGauge.averaged S U n) Λ)) μ)) := by
  classical
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  set h := hS R₀ with hhdef
  have hLh : R₀.L = 2 * h + 1 := SequenceAverages.L_eq R₀
  have hh1 : 1 ≤ h := by omega
  have hLr := Lr_pos h
  obtain ⟨r, hr, -, hlog⟩ := RelativeAverage.log_mem_lie G hGc
  set rM : ℝ := r / (16 * Lr h) with hrMdef
  have hrM : 0 < rM := div_pos hr (by positivity)
  obtain ⟨M₁c, R₁c, ϱc, γ₀, a₉c, hγ₀, ha₉c, hcoer⟩ := GamR_coercive_final hG hGc hconn hN R₀ hrM
  obtain ⟨cS, hcS, hmb⟩ := step_moved_bondHyp hG hGc hN h hh1 hrM
  obtain ⟨ε, hε, hReg⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh1
  refine ⟨max M₁c 1, max R₁c 1, ϱc, γ₀, min a₉c (min cS (ε / Lr h ^ 2)), hγ₀,
    lt_min ha₉c (lt_min hcS (by positivity)), ?_⟩
  intro S n hSL hn hMM hRM6 hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα Λ μ
  have hhS : hS S = h := hS_eq_of_L hSL
  have hLpos : 0 < S.L := S.Lpos
  -- the numbers
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ min a₉c (min cS (ε / Lr h ^ 2)) := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have : 6 * S.L * 1 * 1 ≤ 6 * S.L * max R₁c 1 * max M₁c 1 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) (le_max_right _ _)
    omega
  have hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 6 * S.L * 1 * 1 ≤ 6 * S.L * max R₁c 1 * max M₁c 1 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) (le_max_right _ _)
    exact_mod_cast (by omega : 5 * S.L ≤ S.R * S.L ^ S.mM)
  have hαS : α₀ ≤ cS := hα₀a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε := by
    have h1 := hα₀a.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hLS : (S.L : ℝ) = Lr h := by rw [← hhS]; simp only [Lr]; exact_mod_cast L_eq S
    rw [hLS]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < Lr h ^ 2)).1 h1
    linarith
  have hRegS : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε := by rw [hhS]; exact hReg
  -- the background pair `(0, J(U))` and the bond hypotheses at `Mⁿ(U)`
  have hJ := current_lieC_of_G hG (oldSeq S n) hGc hconn hU.1
  have hp₀ : ((0 : Form1 N (SequenceAverages.N0 S)), current (PairConcrete.aC (oldSeq S n)) hG U) ∈
      PairDomain hG (oldSeq S n) U cS := by
    refine ⟨fun ν x => ⟨(G.lieCSubmodule hG).zero_mem, hJ ν x⟩, fun ν x => ⟨?_, ?_, fun ν' => ?_⟩⟩
    · show WalkLocal.vectorBlockSpacing (oldSeq S n) x * ‖(0 : Mat)‖ < cS
      rw [norm_zero, mul_zero]
      exact hcS
    · show WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (PairConcrete.aC (oldSeq S n)) hG U ν x -
        current (PairConcrete.aC (oldSeq S n)) hG U ν x‖ < cS
      rw [sub_self, norm_zero, mul_zero]
      exact hcS
    · show WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 2 *
        ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ • (Ad (U ν' x) (0 : Mat) - (0 : Mat))‖ < cS
      simp only [Ad, mul_zero, zero_mul, sub_zero, smul_zero, norm_zero]
      exact hcS
  have hVeq : Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
      (0 : Form1 N (SequenceAverages.N0 S)))) n = RetainedGauge.averaged S U n := by
    rw [smul_zero, RelativeAverage.moveC_zero]
    rfl
  let u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN := fun c' =>
    axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c') (hS S)
  have hBH : ∀ c' ∈ cO S n, ∃ A : Form1 N (nn (hS S) S.mT S.k n),
      BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c') c'.1 (RetainedGauge.averaged S U n) (u c') A := by
    intro c' hc'
    obtain ⟨A, -, hB⟩ := hmb S hhS hn hRM4 hU hα₀.le hαS hp₀ le_rfl c' hc'
    rw [hVeq] at hB
    exact ⟨_, hB⟩
  let A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n) := fun c' =>
    if hc' : c' ∈ cO S n then Classical.choose (hBH c' hc') else 0
  have H : ∀ c' ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c') c'.1 (RetainedGauge.averaged S U n)
      (u c') (A c') := by
    intro c' hc'
    have hA : A c' = Classical.choose (hBH c' hc') := dif_pos hc'
    rw [hA]
    exact Classical.choose_spec (hBH c' hc')
  have hV : ∀ b ∈ bOext S n, RetainedGauge.averaged S U n b.1 b.2 ∈ G.carrier := fun b hb =>
    averaged_mem_G_bOext S hG U hRegS (regularNear_of_regularField hG n hα₀.le hU) hα₀.le hαε hRM5 hn hb
  -- the coercivity of (i) at the real setting
  have hrMG : rM ≤ r / (16 * Lr (hS S)) := by rw [hhS]
  have hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie :=
    fun W hW hWr => (hlog W hW r hWr le_rfl).1
  have hc1 := hcoer S n hSL hn ((le_max_left _ _).trans hMM)
    (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_left _ _)) hRM6) hϱ hΩ2 ΩD
    hW hcells hΩD U α₀ hα₀ hU (hMα.trans (min_le_left _ _)) hr hLog hrMG
    (bgSetting S n hn (RetainedGauge.averaged S U n) u A H hV) rfl (fun c => bgSetting_cset c)
    (fun b => bgSetting_bset b) bgSetting_isReal Λ
  -- the relabelling
  set e := idxOEquiv hG (bgSetting S n hn (RetainedGauge.averaged S U n) u A H hV) (fun b => bgSetting_bStar_iff b) Λ
    with he
  have hM : (GamV hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (RetainedGauge.averaged S U n) Λ).map
      Complex.re = (GamR hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U)
        (bgSetting S n hn (RetainedGauge.averaged S U n) u A H hV) Λ).submatrix e e := by
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, GamR]
    exact congrArg Complex.re (GamV_eq_GamC_of hG (bgSetting S n hn (RetainedGauge.averaged S U n) u A H hV)
      bgSetting_cset_eq (fun b hb => (bgSetting_bStar_iff b).2 hb) ΩD U _ Λ i j)
  have hcoerO : ∀ x : IdxO hG S n Λ → ℝ, γ₀ * ∑ i, x i ^ 2 ≤ x ⬝ᵥ ((GamV hG S n ΩD U
      (current (PairConcrete.aC (oldSeq S n)) hG U) (RetainedGauge.averaged S U n) Λ).map Complex.re).mulVec x := by
    intro x
    rw [hM]
    exact coercive_submatrix e _ hc1 x
  exact coercive_scalC _ (GamV_symm hG S n ΩD U _ _ Λ) hcoerO μ

/-! ### The lemma of Schwarz, the test of Schur, and the coercivity at the pairs -/

/-- **The lemma of Schwarz on a disc**: a function holomorphic on `|t| < K`, `K > 1`, with `|f| ≤ M` there, satisfies
`|f(1) − f(0)| ≤ 2M/K` (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`, the disc being mapped into the closed disc of
radius `2M` about `f(0)`). -/
lemma schwarz_diff {f : ℂ → ℂ} {K M : ℝ} (hK : 1 < K) (hf : ∀ t : ℂ, ‖t‖ < K → AnalyticAt ℂ f t)
    (hb : ∀ t : ℂ, ‖t‖ < K → ‖f t‖ ≤ M) : ‖f 1 - f 0‖ ≤ 2 * M / K := by
  have hd : DifferentiableOn ℂ f (Metric.ball 0 K) := fun t ht =>
    (hf t (by simpa using ht)).differentiableAt.differentiableWithinAt
  have h0 : ‖f 0‖ ≤ M := hb 0 (by simp only [norm_zero]; linarith)
  have hmaps : Set.MapsTo f (Metric.ball 0 K) (Metric.closedBall (f 0) (2 * M)) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := hb t (by simpa using ht)
    calc ‖f t - f 0‖ ≤ ‖f t‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps
    (show (1 : ℂ) ∈ Metric.ball (0 : ℂ) K by simpa using hK)
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one] at h
  exact h

section Schur

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The test of Schur for a quadratic form**: if `‖D(i, j)‖ ≤ w(i, j)` with `w` symmetric and
`Σ_j w(i, j) ≤ W`, then `|re⟨μ, Dμ⟩| ≤ W‖μ‖²`, by `|μ_i||μ_j| ≤ (|μ_i|² + |μ_j|²)/2`. -/
lemma abs_re_inner_le (D : Matrix ι ι ℂ) (w : ι → ι → ℝ) (hw : ∀ i j, w i j = w j i)
    (hD : ∀ i j, ‖D i j‖ ≤ w i j) {W : ℝ} (hW : ∀ i, ∑ j, w i j ≤ W) (μ : L2 ι ℂ) :
    |RCLike.re (inner ℂ μ (kerApply (scalKerC D) μ))| ≤ W * ‖μ‖ ^ 2 := by
  set m : ι → ℝ := fun i => ‖μ.ofLp i‖ with hm
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => (norm_nonneg _).trans (hD i j)
  have h1 : ‖inner ℂ μ (kerApply (scalKerC D) μ)‖ ≤ ∑ i, ∑ j, w i j * (m i * m j) := by
    rw [PiLp.inner_apply]
    simp only [kerApply_scalKerC, inner_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_mul]
    calc ‖μ.ofLp i‖ * (‖D i j‖ * ‖μ.ofLp j‖) = ‖D i j‖ * (m i * m j) := by simp only [hm]; ring
      _ ≤ w i j * (m i * m j) := mul_le_mul_of_nonneg_right (hD i j) (by positivity)
  have e1 : ∑ i, ∑ j, w i j * m j ^ 2 = ∑ i, m i ^ 2 * ∑ j, w i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw]; ring
  have e3 : ∑ i, ∑ j, w i j * m i ^ 2 = ∑ i, m i ^ 2 * ∑ j, w i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i, ∑ j, w i j * (m i * m j) ≤ W * ∑ i, m i ^ 2 := by
    calc ∑ i, ∑ j, w i j * (m i * m j) ≤ ∑ i, ∑ j, (w i j * m i ^ 2 + w i j * m j ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have := two_mul_le_add_sq (m i) (m j)
            nlinarith [hw0 i j]
      _ = (∑ i, ∑ j, w i j * m i ^ 2 + ∑ i, ∑ j, w i j * m j ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ = ∑ i, m i ^ 2 * ∑ j, w i j := by rw [e1, e3]; ring
      _ ≤ ∑ i, m i ^ 2 * W := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hW i) (sq_nonneg _)
      _ = W * ∑ i, m i ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc |RCLike.re (inner ℂ μ (kerApply (scalKerC D) μ))| ≤ ‖inner ℂ μ (kerApply (scalKerC D) μ)‖ :=
        RCLike.abs_re_le_norm _
    _ ≤ W * ∑ i, m i ^ 2 := h1.trans h2
    _ = W * ‖μ‖ ^ 2 := by rw [norm_sq_L2]

/-- The quadratic form of a kernel is additive in the kernel. -/
lemma inner_kerApply_scalKerC_add (A B : Matrix ι ι ℂ) (μ : L2 ι ℂ) :
    inner ℂ μ (kerApply (scalKerC (A + B)) μ) =
      inner ℂ μ (kerApply (scalKerC A) μ) + inner ℂ μ (kerApply (scalKerC B) μ) := by
  simp only [PiLp.inner_apply, kerApply_scalKerC, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
    inner_add_right]

/-- **The coercivity survives a perturbation which is small in the sense of Schur**: if `Γ₀` is coercive with `γ₀`
and `‖(Γ − Γ₀)(i, j)‖ ≤ w(i, j)` with `w` symmetric of row sums at most `W ≤ γ₀/2`, then `Γ` is coercive with
`γ₀/2`. -/
lemma coercive_of_perturb (Γ₀ Γ : Matrix ι ι ℂ) {γ₀ W : ℝ}
    (h₀ : ∀ μ : L2 ι ℂ, γ₀ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (scalKerC Γ₀) μ)))
    (w : ι → ι → ℝ) (hw : ∀ i j, w i j = w j i) (hD : ∀ i j, ‖Γ i j - Γ₀ i j‖ ≤ w i j)
    (hW : ∀ i, ∑ j, w i j ≤ W) (hWγ : W ≤ γ₀ / 2) (μ : L2 ι ℂ) :
    γ₀ / 2 * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (scalKerC Γ) μ)) := by
  have e : Γ = Γ₀ + (Γ - Γ₀) := (add_sub_cancel Γ₀ Γ).symm
  have hS := abs_re_inner_le (Γ - Γ₀) w hw (fun i j => by rw [Matrix.sub_apply]; exact hD i j) hW μ
  rw [e, inner_kerApply_scalKerC_add, map_add]
  have h1 := h₀ μ
  have h2 := neg_abs_le (RCLike.re (inner ℂ μ (kerApply (scalKerC (Γ - Γ₀)) μ)))
  have h3 : W * ‖μ‖ ^ 2 ≤ γ₀ / 2 * ‖μ‖ ^ 2 := mul_le_mul_of_nonneg_right hWγ (sq_nonneg _)
  linarith

end Schur

section Path

variable [NeZero N] {G : GaugeGroup N}

/-- **The segment of the Schwarz step lies in the domain**: for a pair `p` of `PairDomain` with `a'` and `|t| < K`,
`(tA', J(U) + t(𝐉 − J(U)))` is a pair of `PairDomain` with `Ka'`: its forms take values in `𝔤^c`, and the three
quantities of the domain are multiplied by `|t|`. -/
lemma path_mem_pairDomain (hG : G.LieInput) {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {a' K : ℝ}
    (ha' : 0 < a') (hJ : ∀ μ x, current (PairConcrete.aC S) hG U μ x ∈ G.lieC)
    {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (hp : p ∈ PairDomain hG S U a')
    {t : ℂ} (ht : ‖t‖ < K) :
    (t • p.1, current (PairConcrete.aC S) hG U + t • (p.2 - current (PairConcrete.aC S) hG U)) ∈
      PairDomain hG S U (K * a') := by
  have hlt : ∀ {s : ℝ}, s < a' → ‖t‖ * s < K * a' := fun {s} hs =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs.le (norm_nonneg t)) (mul_lt_mul_of_pos_right ht ha')
  refine ⟨fun μ x => ⟨?_, ?_⟩, fun μ x => ⟨?_, ?_, fun ν => ?_⟩⟩
  · show t • p.1 μ x ∈ G.lieC
    exact (G.lieCSubmodule hG).smul_mem t (hp.1 μ x).1
  · show current (PairConcrete.aC S) hG U μ x + t • (p.2 μ x - current (PairConcrete.aC S) hG U μ x) ∈ G.lieC
    exact (G.lieCSubmodule hG).add_mem (hJ μ x)
      ((G.lieCSubmodule hG).smul_mem t ((G.lieCSubmodule hG).sub_mem (hp.1 μ x).2 (hJ μ x)))
  · show WalkLocal.vectorBlockSpacing S x * ‖t • p.1 μ x‖ < K * a'
    rw [norm_smul, mul_left_comm]
    exact hlt (hp.2 μ x).1
  · show WalkLocal.vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x +
      t • (p.2 μ x - current (PairConcrete.aC S) hG U μ x) - current (PairConcrete.aC S) hG U μ x‖ < K * a'
    rw [add_sub_cancel_left, norm_smul, mul_left_comm]
    exact hlt (hp.2 μ x).2.1
  · show WalkLocal.vectorBlockSpacing S x ^ 2 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ •
      (Ad (U ν x) (t • p.1 μ (x + unit _ ν)) - t • p.1 μ x)‖ < K * a'
    rw [Ad_smul, ← smul_sub, smul_comm, norm_smul, mul_left_comm]
    exact hlt ((hp.2 μ x).2.2 ν)

/-- The segment `t ↦ (tA', J(U) + t(𝐉 − J(U)))` is holomorphic (it is affine). -/
lemma path_analyticAt {S : SeqDom} (J₀ : Form1 N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) (t₀ : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => (t • p.1, J₀ + t • (p.2 - J₀))) t₀ := by
  have h1 : AnalyticAt ℂ (fun t : ℂ => ((0 : Form1 N (SequenceAverages.N0 S)), J₀) +
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (p.1, p.2 - J₀)) t) t₀ :=
    analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)
  refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Prod.smul_mk, Prod.mk_add_mk,
    zero_add]

/-- **The entries along the segment (the Schwarz step)**: for a function `F` of the pairs which is holomorphic and
bounded by `M` on `PairDomain` with `Ka'`, `K > 1`, `|F(p) − F(0, J(U))| ≤ 2M/K` at every pair `p` with `a'`. -/
lemma pair_diff_bound (hG : G.LieInput) {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {a' K M : ℝ}
    (ha' : 0 < a') (hK : 1 < K) (hJ : ∀ μ x, current (PairConcrete.aC S) hG U μ x ∈ G.lieC)
    (F : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ)
    (hA : ∀ q ∈ PairDomain hG S U (K * a'), AnalyticAt ℂ F q)
    (hB : ∀ q ∈ PairDomain hG S U (K * a'), ‖F q‖ ≤ M)
    {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (hp : p ∈ PairDomain hG S U a') :
    ‖F p - F (0, current (PairConcrete.aC S) hG U)‖ ≤ 2 * M / K := by
  set J₀ := current (PairConcrete.aC S) hG U with hJ₀
  have hmem := fun (t : ℂ) (ht : ‖t‖ < K) => path_mem_pairDomain hG ha' hJ hp ht
  have h := schwarz_diff (f := fun t : ℂ => F (t • p.1, J₀ + t • (p.2 - J₀))) hK
    (fun t ht => AnalyticAt.comp (g := F) (f := fun t : ℂ => (t • p.1, J₀ + t • (p.2 - J₀))) (x := t)
      (hA _ (hmem t ht)) (path_analyticAt J₀ p t)) (fun t ht => hB _ (hmem t ht))
  have e1 : ((1 : ℂ) • p.1, J₀ + (1 : ℂ) • (p.2 - J₀)) = p := by
    rw [one_smul, one_smul, add_sub_cancel]
  have e0 : ((0 : ℂ) • p.1, J₀ + (0 : ℂ) • (p.2 - J₀)) = ((0 : Form1 N (SequenceAverages.N0 S)), J₀) := by
    rw [zero_smul, zero_smul, add_zero]
  simp only [e1, e0] at h
  exact h

end Path

/-- The count of the coordinates of `𝖻^*(Λ)` read from the step: `Σ_je^{−t|z₀ − b_j|_∞} ≤ 4r(2/(1 − e^{−t/4}))⁴`
(`sum_exp_Idx_le` for `IdxO`). -/
lemma sum_exp_IdxO_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ)
    (Λ : Set (Tor (ellT S.L S.mT))) (z₀ : Site (nn (hS S) S.mT S.k n)) {t : ℝ} (ht : 0 < t) :
    ∑ j : IdxO hG S n Λ, Real.exp (-(t * Blocks.dinf z₀ j.1.1.2)) ≤
      4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(t / 4)))) ^ 4 := by
  classical
  set g : Fin 4 × Site (nn (hS S) S.mT S.k n) → ℝ := fun b => Real.exp (-(t * Blocks.dinf z₀ b.2)) with hg
  have hg0 : ∀ b, 0 ≤ g b := fun b => (Real.exp_pos _).le
  have h1 : ∑ j : IdxO hG S n Λ, Real.exp (-(t * Blocks.dinf z₀ j.1.1.2)) =
      Module.finrank ℝ (HS hG) * ∑ b : {b // b ∈ bStarOL S n Λ}, g b.1 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hg]
    rw [Finset.mul_sum]
  have h2 : ∑ b : {b // b ∈ bStarOL S n Λ}, g b.1 ≤ ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), g b := by
    rw [Finset.sum_coe_sort (bStarOL S n Λ) g]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hg0 b
  have h3 : ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), g b = 4 * ∑ z, Real.exp (-(t * Blocks.dinf z₀ z)) := by
    rw [Fintype.sum_prod_type]
    simp only [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h4 := Blocks.sum_exp_dinf_le z₀ ht
  rw [h1]
  calc (Module.finrank ℝ (HS hG) : ℝ) * ∑ b : {b // b ∈ bStarOL S n Λ}, g b.1
      ≤ Module.finrank ℝ (HS hG) * (4 * (2 / (1 - Real.exp (-(t / 4)))) ^ 4) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (Nat.cast_nonneg _)
        rw [h3]; linarith
    _ = _ := by ring

/-- `GamV` at the pair `(0, J)` is `GamV` at `(U, J)` with `V^{(n)} = Mⁿ(U)`. -/
lemma GamV_at_zero [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (Λ : Set (Tor (ellT S.L S.mT))) :
    GamV hG S n ΩD (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
        (0 : Form1 N (SequenceAverages.N0 S)))) J
      (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
        (0 : Form1 N (SequenceAverages.N0 S)))) n) Λ =
    GamV hG S n ΩD U J (RetainedGauge.averaged S U n) Λ := by
  have hVq : Vq (hS S) S.mT S.k U n = RetainedGauge.averaged S U n := rfl
  have h0 := RelativeAverage.moveC_zero (n := SequenceAverages.N0 (oldSeq S n)) U
  rw [smul_zero, RelativeAverage.moveC_zero, hVq]
  exact congrArg (fun V => GamV hG S n ΩD V J (RetainedGauge.averaged S U n) Λ) h0

/-- **(S5) Positivity at the pairs of (iii)**: there are `M₁, R₁, ϱ` and `γ, a > 0`, depending on `L` and `G` only,
such that in the setting of a step at a regular `U` with `Mα₀ ≤ a' ≤ a`, the kernel
`Γ(p) = GamV(e^{ia₀A'}U, 𝐉, Mⁿ(e^{ia₀A'}U))` satisfies `re⟨μ, Γ(p)μ⟩ ≥ γ‖μ‖²` at every pair `p = (A', 𝐉)` of
`PairDomain` with `a'`. The entries along the segment `t ↦ (tA', J(U) + t(𝐉 − J(U)))`, `|t| < K`, which lies in
`PairDomain` with `Ka'` (`path_mem_pairDomain`), are holomorphic (`pair_entry_analytic`) and bounded by
`κ_Ce^{−θ|b_i − b_j|_∞}` (`pair_entry_bound`), so that the lemma of Schwarz gives
`‖Γ(p)(i, j) − Γ(0, J(U))(i, j)‖ ≤ (2κ_C/K)e^{−θ|b_i − b_j|_∞}` (`pair_diff_bound`); with
`K = 4κ_CK_s/γ₀ + 2`, `K_s` the count of `sum_exp_IdxO_le`, the test of Schur bounds the perturbation by `γ₀/2`, and
`Γ(0, J(U))` is coercive with `γ₀` (`bg_coercive`, `GamV_at_zero`). -/
theorem pair_coercive [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) :
    ∃ (M₁ R₁ : ℕ) (ϱ γ a : ℝ), 0 < γ ∧ 0 < a ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
    ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a' → a' ≤ a →
    ∀ p ∈ PairDomain hG (oldSeq S n) U a', ∀ (Λ : Set (Tor (ellT S.L S.mT))) (μ : L2 (IdxO hG S n Λ) ℂ),
      γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (scalKerC (GamV hG S n ΩD
        (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) p.2
        (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ)) μ)) := by
  classical
  obtain ⟨M₁b, R₁b, ϱb, γ₀, ab, hγ₀, hab, hBG⟩ := bg_coercive hG hGc hconn hN R₀
  obtain ⟨M₁e, R₁e, ϱe, ae, κC, θ, hae, hκC, hθ, hPE⟩ := pair_entry_bound hG hGc hconn hN R₀
  obtain ⟨M₁h, R₁h, ϱh, ah, hah, hPH⟩ := pair_entry_analytic hG hGc hconn hN R₀
  set Ks : ℝ := 4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 4)))) ^ 4 with hKs
  have hKs0 : 0 ≤ Ks := by
    have h1 : Real.exp (-(θ / 4)) < 1 := by
      have := Real.exp_lt_exp.2 (show -(θ / 4) < 0 by linarith); rwa [Real.exp_zero] at this
    have : 0 < 1 - Real.exp (-(θ / 4)) := by linarith
    positivity
  set K : ℝ := 4 * κC * Ks / γ₀ + 2 with hK
  have hK1 : 1 < K := by
    have : 0 ≤ 4 * κC * Ks / γ₀ := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  refine ⟨max M₁b (max M₁e M₁h), max R₁b (max R₁e R₁h), max ϱb (max ϱe ϱh), γ₀ / 2,
    min ab (min (ae / K) (ah / K)), by positivity, lt_min hab (lt_min (div_pos hae hK0) (div_pos hah hK0)), ?_⟩
  intro S n hSL hn hMM hRM6 hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU a' hMα ha'a p hp Λ μ
  -- the hypotheses of the three inputs
  have hMb : M₁b ≤ S.L ^ S.mM := (le_max_left _ _).trans hMM
  have hMe : M₁e ≤ S.L ^ S.mM := ((le_max_left _ _).trans (le_max_right _ _)).trans hMM
  have hMh : M₁h ≤ S.L ^ S.mM := ((le_max_right _ _).trans (le_max_right _ _)).trans hMM
  have hR6 : ∀ {R M : ℕ}, R ≤ max R₁b (max R₁e R₁h) → M ≤ max M₁b (max M₁e M₁h) →
      6 * S.L * R * M ≤ S.R * S.L ^ S.mM :=
    fun hR hM' => le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hM') hRM6
  have hϱb : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_left _ _).trans hϱ
  have hϱe : ϱe ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱh : ϱh ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  -- the sizes
  have hMα0 : 0 < ((S.L ^ S.mM : ℕ) : ℝ) * α₀ := by
    have : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos S.mM
    positivity
  have ha' : 0 < a' := hMα0.trans_le hMα
  have hKa : a' ≤ K * a' := le_mul_of_one_le_left ha'.le hK1.le
  have hKae : K * a' ≤ ae := by
    have := ha'a.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hK0] at this
    linarith
  have hKah : K * a' ≤ ah := by
    have := ha'a.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hK0] at this
    linarith
  have hJ := current_lieC_of_G hG (oldSeq S n) hGc hconn hU.1
  -- the background, at the pair `(0, J(U))`
  have h₀ : ∀ ν : L2 (IdxO hG S n Λ) ℂ, γ₀ * ‖ν‖ ^ 2 ≤ RCLike.re (inner ℂ ν (kerApply (scalKerC (GamV hG S n ΩD
      (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • (0 : Form1 N (SequenceAverages.N0 S))))
      (current (PairConcrete.aC (oldSeq S n)) hG U)
      (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
        (0 : Form1 N (SequenceAverages.N0 S)))) n) Λ)) ν)) := by
    intro ν
    rw [GamV_at_zero]
    exact hBG S n hSL hn hMb (hR6 (le_max_left _ _) (le_max_left _ _)) hϱb hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU
      (hMα.trans (ha'a.trans (min_le_left _ _))) Λ ν
  -- the entries along the segment
  have hD : ∀ i j, ‖GamV hG S n ΩD
        (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) p.2
        (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ i j -
      GamV hG S n ΩD
        (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • (0 : Form1 N (SequenceAverages.N0 S))))
        (current (PairConcrete.aC (oldSeq S n)) hG U)
        (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
          (0 : Form1 N (SequenceAverages.N0 S)))) n) Λ i j‖ ≤
      2 * (κC * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) / K := by
    intro i j
    have h := pair_diff_bound hG ha' hK1 hJ
      (fun q => GamV hG S n ΩD (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) q.2
        (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n) Λ i j)
      (fun q hq => hPH S n hSL hn hMh (hR6 ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))) hϱh ΩD hW hcells U α₀ hα₀ hU (hMα.trans hKa) hKah q hq
        Λ i j)
      (fun q hq => hPE S n hSL hn hMe (hR6 ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _))) hϱe ΩD hW hcells U α₀ hα₀ hU (hMα.trans hKa) hKae q hq
        Λ i j) hp
    exact h
  -- the test of Schur
  have hsum : ∀ i : IdxO hG S n Λ, ∑ j : IdxO hG S n Λ,
      2 * (κC * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) / K ≤ 2 * κC / K * Ks := by
    intro i
    have e : ∑ j : IdxO hG S n Λ, 2 * (κC * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) / K =
        2 * κC / K * ∑ j : IdxO hG S n Λ, Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (sum_exp_IdxO_le hG S n Λ i.1.1.2 hθ) (by positivity)
  have hWγ : 2 * κC / K * Ks ≤ γ₀ / 2 := by
    have hγK : γ₀ * K = 4 * κC * Ks + 2 * γ₀ := by
      rw [hK]; field_simp
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    nlinarith
  exact coercive_of_perturb _ _ h₀ (fun i j => 2 * (κC * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) / K)
    (fun i j => by simp only [Blocks.dinf_comm i.1.1.2 j.1.1.2]) hD hsum hWγ μ

end RetainedUnit
end CoreLean

end
