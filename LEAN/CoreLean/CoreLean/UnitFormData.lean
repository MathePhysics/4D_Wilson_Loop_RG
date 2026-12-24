module

public import CoreLean.UnitFormGamma

@[expose] public section

/-! # `lem:unit-form-walks`, (UF3b): forms on `𝖻(𝒪)` as data on the layer `n`

A bond `b ∈ 𝖻(𝒪)` of `T^{(n)}` carries the bond `(n, b₋, μ_b)` of the layers of the old sequence (`lbOf`,
`isLayerBond_bO`), and different bonds carry different bonds (`levelPoint_inj'`). So a form `B` on `T^{(n)}` gives the
data `liftFL B` (its value at the bond carried, `0` at the other bonds of the layers), and the data give the form
`formOfDataL 𝖻(𝒪)`; on the forms supported in `𝖻(𝒪)` these are inverse to each other and isometric for the pairings
`Σ ntr(BB')` (`pF_eq_wpair`). The operator `C = CmapV` reads its argument on `𝖻^*(𝒪)` and has its values in `𝖻(𝒪)`
(`CmapV_supp`), and at a setting of the step `C` of the setting is `CmapV` on the forms supported in `𝖻^*(𝒪)`
(`Cmap_eq_CmapV_of`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Bd" => Fin 4 × Site (nn (hS S) S.mT S.k n)

/-- **The bond of the layers carried by `b ∈ 𝖻(𝒪)`.** -/
def lbOf (hn : n < S.k) (b : Bd) (hb : b ∈ bO S n) : LBond (oldSeq S n) :=
  ⟨((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4), isLayerBond_bO hn hb⟩

omit [NeZero N] in
lemma fromBO_lbOf (hn : n < S.k) {b : Bd} (hb : b ∈ bO S n) : FromBO S n (lbOf hn b hb) := ⟨b, hb, rfl⟩

omit [NeZero N] in
/-- Two bonds carrying the same bond of the layers are equal. -/
lemma bond_eq_of_triple {b b' : Bd}
    (h : ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = (n, levelPoint S n b'.2, b'.1)) :
    b = b' := by
  obtain ⟨-, e2⟩ := Prod.mk.inj h
  obtain ⟨e3, e4⟩ := Prod.mk.inj e2
  exact Prod.ext e4 (CoreLean.RetainedGauge.levelPoint_injective S n e3)

omit [NeZero N] in
lemma fromBO_choose_eq {c : LBond (oldSeq S n)} (hc : FromBO S n c) {b : Bd}
    (hbc : ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) : hc.choose = b :=
  bond_eq_of_triple (hc.choose_spec.2.trans hbc.symm)

omit [NeZero N] in
lemma lbOf_eq {hn : n < S.k} {b : Bd} {hb : b ∈ bO S n} {c : LBond (oldSeq S n)}
    (hbc : ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) : lbOf hn b hb = c :=
  Subtype.ext hbc

variable (S n) in
open Classical in
/-- **A form as data on the layer `n`**: its value at the bond of `𝖻(𝒪)` carrying the bond, `0` elsewhere. -/
def liftFL : Fm →ₗ[ℂ] Dat :=
  LinearMap.pi fun c => if h : FromBO S n c then
    (LinearMap.proj h.choose.2 : (Site (nn (hS S) S.mT S.k n) → Mat) →ₗ[ℂ] Mat) ∘ₗ
      (LinearMap.proj h.choose.1 : Fm →ₗ[ℂ] (Site (nn (hS S) S.mT S.k n) → Mat))
  else 0

omit [NeZero N] in
lemma liftFL_of {c : LBond (oldSeq S n)} (hc : FromBO S n c) (B : Fm) :
    liftFL S n B c = B hc.choose.1 hc.choose.2 := by
  classical
  simp only [liftFL, LinearMap.pi_apply, dif_pos hc, LinearMap.comp_apply, LinearMap.proj_apply]

omit [NeZero N] in
lemma liftFL_of_not {c : LBond (oldSeq S n)} (hc : ¬ FromBO S n c) (B : Fm) : liftFL S n B c = 0 := by
  classical
  simp only [liftFL, LinearMap.pi_apply, dif_neg hc, LinearMap.zero_apply]

omit [NeZero N] in
lemma liftFL_lbOf (hn : n < S.k) {b : Bd} (hb : b ∈ bO S n) (B : Fm) : liftFL S n B (lbOf hn b hb) = B b.1 b.2 := by
  rw [liftFL_of (fromBO_lbOf hn hb), fromBO_choose_eq (fromBO_lbOf hn hb) rfl]

omit [NeZero N] in
/-- `formOfDataL` at a bond of `S ⊆ 𝖻(𝒪)`. -/
lemma formOfDataL_of_mem (hn : n < S.k) {Sb : Set Bd} (hSb : Sb ⊆ bO S n) (ν : Dat) {b : Bd} (hb : b ∈ Sb) :
    formOfDataL S n Sb ν b.1 b.2 = ν (lbOf hn b (hSb hb)) := by
  classical
  have hex : (b.1, b.2) ∈ Sb ∧ ∃ c : LBond (oldSeq S n),
      ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 := ⟨hb, ⟨lbOf hn b (hSb hb), rfl⟩⟩
  simp only [formOfDataL, LinearMap.pi_apply, dif_pos hex, LinearMap.proj_apply]
  congr 1
  exact (lbOf_eq hex.2.choose_spec).symm

omit [NeZero N] in
lemma formOfDataL_of_not {Sb : Set Bd} (ν : Dat) {b : Bd} (hb : b ∉ Sb) : formOfDataL S n Sb ν b.1 b.2 = 0 := by
  classical
  have hex : ¬ ((b.1, b.2) ∈ Sb ∧ ∃ c : LBond (oldSeq S n),
      ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) := fun h => hb h.1
  simp only [formOfDataL, LinearMap.pi_apply, dif_neg hex, LinearMap.zero_apply]

omit [NeZero N] in
lemma restrS_apply (Sb : Set Bd) (ν : Dat) (c : LBond (oldSeq S n)) :
    restrS S n Sb ν c = if ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then
      ν c else 0 := by
  classical
  simp only [restrS, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
  split_ifs <;> rfl

omit [NeZero N] in
/-- **`R_S = R_{𝖻(𝒪)}1_S`** for `S ⊆ 𝖻(𝒪)`. -/
lemma formOfDataL_restrS (hn : n < S.k) {Sb : Set Bd} (hSb : Sb ⊆ bO S n) (ν : Dat) :
    formOfDataL S n Sb ν = formOfDataL S n (bO S n) (restrS S n Sb ν) := by
  funext μ z
  by_cases hS : (μ, z) ∈ Sb
  · rw [formOfDataL_of_mem hn hSb ν (b := (μ, z)) hS,
      formOfDataL_of_mem hn subset_rfl _ (b := (μ, z)) (hSb hS), restrS_apply, if_pos ⟨(μ, z), hS, rfl⟩]
  · rw [formOfDataL_of_not ν (b := (μ, z)) hS]
    by_cases hO : (μ, z) ∈ bO S n
    · rw [formOfDataL_of_mem hn subset_rfl _ (b := (μ, z)) hO, restrS_apply, if_neg]
      rintro ⟨b, hb, hbc⟩
      exact hS (bond_eq_of_triple (b := b) (b' := (μ, z)) hbc ▸ hb)
    · exact (formOfDataL_of_not _ (b := (μ, z)) hO).symm

omit [NeZero N] in
/-- **`R_{𝖻(𝒪)}` after `liftFL`** is the restriction to `𝖻(𝒪)`. -/
lemma formOfDataL_liftFL (hn : n < S.k) (B : Fm) (μ : Fin 4) (z : Site (nn (hS S) S.mT S.k n)) :
    formOfDataL S n (bO S n) (liftFL S n B) μ z = if (μ, z) ∈ bO S n then B μ z else 0 := by
  split_ifs with h
  · rw [formOfDataL_of_mem hn subset_rfl _ (b := (μ, z)) h, liftFL_lbOf hn h]
  · exact formOfDataL_of_not _ (b := (μ, z)) h

omit [NeZero N] in
/-- **The pairings agree on the forms supported in `𝖻(𝒪)`**: `Σ_{μ,z}ntr(B_μ(z)B'_μ(z)) = Σ_c ntr(B(c)B'(c))`. -/
lemma pF_eq_wpair (hn : n < S.k) (B B' : Fm) (hB : ∀ μ z, (μ, z) ∉ bO S n → B μ z = 0) :
    pF S n B B' = wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) (liftFL S n B) (liftFL S n B') := by
  classical
  rw [pairForm1_apply', wpair_apply]
  simp only [wpair_apply, one_pow, one_mul]
  rw [← Fintype.sum_prod_type' (f := fun μ z => ntr (B μ z * B' μ z))]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Bd => b ∈ bO S n)]
  have h0 : ∑ b ∈ Finset.univ.filter (fun b : Bd => b ∉ bO S n), ntr (B b.1 b.2 * B' b.1 b.2) = 0 :=
    Finset.sum_eq_zero fun b hb => by
      rw [hB b.1 b.2 (Finset.mem_filter.1 hb).2, Matrix.zero_mul]; simp [ntr]
  rw [h0, add_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => FromBO S n c)]
  have h1 : ∑ c ∈ Finset.univ.filter (fun c => ¬ FromBO S n c), ntr (liftFL S n B c * liftFL S n B' c) = 0 :=
    Finset.sum_eq_zero fun c hc => by
      rw [liftFL_of_not (Finset.mem_filter.1 hc).2, Matrix.zero_mul]; simp [ntr]
  rw [h1, add_zero]
  refine Finset.sum_bij (fun b hb => lbOf hn b (Finset.mem_filter.1 hb).2) ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fromBO_lbOf hn _⟩
  · intro b₁ _ b₂ _ he
    exact bond_eq_of_triple (congrArg Subtype.val he)
  · intro c hc
    obtain ⟨b, hb, hbc⟩ := (Finset.mem_filter.1 hc).2
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, lbOf_eq hbc⟩
  · intro b hb
    rw [liftFL_lbOf hn, liftFL_lbOf hn]

omit [NeZero N] in
/-- **`C` has its values in `𝖻(𝒪)`.** -/
lemma CmapV_supp (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n)) (B : Fm) (μ : Fin 4)
    (z : Site (nn (hS S) S.mT S.k n)) (h : (μ, z) ∉ bO S n) : CmapV S n V B μ z = 0 := by
  classical
  have h1 : restrictStarV S n B μ z = 0 := by
    unfold restrictStarV
    rw [if_neg fun h' => h h'.1]
  have h2 : hmapV S n V (fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
      RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B)) μ z = 0 := by
    unfold hmapV
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [deltaB_apply, if_neg]
    rintro ⟨e1, e2⟩
    have hc' := central_mem_bO S hn c (Finset.mem_filter.1 hc).2
    exact h (by rw [show ((μ, z) : Bd) = cb (hS S) S.mT S.k n c from Prod.ext e1 e2]; exact hc')
  simp only [CmapV, Pi.sub_apply, h1, h2, sub_zero]

omit [NeZero N] in
lemma restrictStarV_idem (B : Fm) : restrictStarV S n (restrictStarV S n B) = restrictStarV S n B := by
  classical
  funext μ z
  unfold restrictStarV
  split_ifs <;> rfl

omit [NeZero N] in
/-- **`C` reads its argument on `𝖻^*(𝒪)`.** -/
lemma CmapV_restrictStarV (V : Config N (nn (hS S) S.mT S.k n)) (B : Fm) :
    CmapV S n V (restrictStarV S n B) = CmapV S n V B := by
  simp only [CmapV, restrictStarV_idem]

omit [NeZero N] in
/-- `C` after `R_{𝖻(𝒪)}liftFL` (the restriction to `𝖻(𝒪) ⊇ 𝖻^*(𝒪)`) is `C`. -/
lemma CmapV_formOfData_liftFL (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n)) (B : Fm) :
    CmapV S n V (formOfDataL S n (bO S n) (liftFL S n B)) = CmapV S n V B := by
  rw [← CmapV_restrictStarV, ← CmapV_restrictStarV V B]
  congr 1
  funext μ z
  classical
  unfold restrictStarV
  split_ifs with h
  · rw [formOfDataL_liftFL hn, if_pos h.1]
  · rfl

/-- **`C` of a setting of the step is `CmapV` on the forms supported in `𝖻^*(𝒪)`**, if `c' = 𝖼(𝒪)` and
`𝖻^*(𝒪) ⊆ b'^*`. -/
lemma Cmap_eq_CmapV_of {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hc : σ.cset = Finset.univ.filter (· ∈ cO S n)) (hbs : ∀ b ∈ bStarO S n, b ∈ σ.bStar) (X : Fm)
    (hX : ∀ μ z, (μ, z) ∉ bStarO S n → X μ z = 0) : σ.Cmap X = CmapV S n σ.Vref X := by
  classical
  have h1 : σ.restrictStar X = X := by
    funext μ z
    unfold CoordSetting.restrictStar
    split_ifs with h
    · rfl
    · exact (hX μ z fun h' => h (hbs _ h')).symm
  have h2 : restrictStarV S n X = X := by
    funext μ z
    unfold restrictStarV
    split_ifs with h
    · rfl
    · exact (hX μ z h).symm
  unfold CoordSetting.Cmap CmapV
  rw [h1, h2, hmap_eq_hmapV σ hc]
  rfl

/-! ### `Γ_S(𝐔, 0)` on the data of the layer `n` -/

omit [NeZero N] in
/-- `R_{𝖻(𝒪)}` of the data concentrated on the bond carried by `b ∈ 𝖻(𝒪)` is the form concentrated on `b`. -/
lemma formOfDataL_single (hn : n < S.k) {b : Bd} (hb : b ∈ bO S n) (Z : Mat) :
    formOfDataL S n (bO S n) (Pi.single (lbOf hn b hb) Z) = deltaB b Z := by
  funext μ z
  rw [deltaB_apply]
  by_cases hO : (μ, z) ∈ bO S n
  · rw [formOfDataL_of_mem hn subset_rfl _ (b := (μ, z)) hO]
    by_cases he : (μ, z) = b
    · subst he
      simp
    · have hne : lbOf hn (μ, z) hO ≠ lbOf hn b hb := fun h' => he (bond_eq_of_triple (congrArg Subtype.val h'))
      rw [Pi.single_eq_of_ne hne, if_neg]
      rintro ⟨e1, e2⟩
      exact he (Prod.ext e1 e2)
  · rw [formOfDataL_of_not _ (b := (μ, z)) hO, if_neg]
    rintro ⟨e1, e2⟩
    exact hO (by rw [show ((μ, z) : Bd) = b from Prod.ext e1 e2]; exact hb)

omit [NeZero N] in
/-- `⟨δ_bZ, W⟩ = ntr(ZW(b))`. -/
lemma pF_deltaB (b : Bd) (Z : Mat) (W : Fm) : pF S n (deltaB b Z) W = ntr (Z * W b.1 b.2) := by
  rw [pairForm1_apply', Finset.sum_eq_single b.1 (fun μ _ hμ => by
      simp [wpair_apply, deltaB_apply, hμ, ntr]) (by simp)]
  rw [wpair_apply, Finset.sum_eq_single b.2 (fun z _ hz => by
      simp [deltaB_apply, hz, ntr]) (by simp)]
  simp [deltaB_apply]

omit [NeZero N] in
/-- `⟨δ_cZ, ν⟩ = ntr(Zν(c))` for the data. -/
lemma wpair_single (c : LBond (oldSeq S n)) (Z : Mat) (ν : Dat) :
    wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) (Pi.single c Z) ν = ntr (Z * ν c) := by
  rw [wpair_apply, Finset.sum_eq_single c (fun c' _ hc' => by
      simp [Pi.single_eq_of_ne hc', ntr]) (by simp)]
  simp

omit [NeZero N] in
lemma wp1_nondegenerate : (wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) (N := N)).Nondegenerate := by
  have h := wpair_nondegenerate (N := N) (fun _ : LBond (oldSeq S n) => (1 : ℝ)) fun _ => one_pos
  simpa using h

omit [NeZero N] in
/-- Matrices with the same pairings with every matrix are equal. -/
lemma eq_of_ntr_mul {A A' : Mat} (h : ∀ Z : Mat, ntr (Z * A) = ntr (Z * A')) : A = A' := by
  have hnd := wpair_nondegenerate (N := N) (fun _ : Unit => (1 : ℝ)) fun _ => one_pos
  have h0 : (fun _ : Unit => A - A') = 0 := by
    refine hnd.2 _ fun g => ?_
    simp only [wpair_apply, Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one, one_mul,
      Matrix.mul_sub]
    have e := h (g default)
    unfold ntr at e ⊢
    rw [Matrix.trace_sub, mul_sub, e, sub_self]
  exact sub_eq_zero.1 (congrFun h0 ())

variable (S n)

/-- **`C` on the data of the layer `n`**: `Ĉ = liftF ∘ C ∘ R_{𝖻(𝒪)}`. -/
def chat (V : Config N (nn (hS S) S.mT S.k n)) : Dat →L[ℂ] Dat :=
  LinearMap.toContinuousLinearMap (liftFL S n ∘ₗ CmapVL S n V ∘ₗ formOfDataL S n (bO S n))

/-- **`Cᵀ` on the data**: the transpose of `Ĉ` for `Σ_c ntr(ν(c)ν'(c))`. -/
def chatT (V : Config N (nn (hS S) S.mT S.k n)) : Dat →L[ℂ] Dat :=
  LinearMap.toContinuousLinearMap
    (transpose (wpair fun _ : LBond (oldSeq S n) => (1 : ℂ)) (wpair fun _ : LBond (oldSeq S n) => (1 : ℂ))
      wp1_nondegenerate (chat S n V).toLinearMap)

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The operator of the form on the data**: `Â = liftF ∘ 𝔄 ∘ R_{𝖻(𝒪)}`. -/
def ahat (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) : Dat →L[ℂ] Dat :=
  LinearMap.toContinuousLinearMap (liftFL S n ∘ₗ formOp hG S n ΩD U V ∘ₗ formOfDataL S n (bO S n))

variable {S n}

/-- `⟨CᵀY, X⟩ = ⟨Y, CX⟩`. -/
lemma cmapT_spec {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Y X : Fm) :
    pF S n (cmapT S n σ Y) X = pF S n Y (σ.Cmap X) :=
  transpose_spec (pF S n) (pF S n) (pF_nondegenerate S n) (CmapL σ) Y X

omit [NeZero N] in
/-- `⟨Ĉᵀμ, ν⟩ = ⟨μ, Ĉν⟩`. -/
lemma chatT_spec (V : Config N (nn (hS S) S.mT S.k n)) (μ ν : Dat) :
    wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) (chatT S n V μ) ν =
      wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ (chat S n V ν) :=
  transpose_spec _ _ wp1_nondegenerate (chat S n V).toLinearMap μ ν

omit [NeZero N] in
lemma chat_apply (V : Config N (nn (hS S) S.mT S.k n)) (ν : Dat) :
    chat S n V ν = liftFL S n (CmapV S n V (formOfDataL S n (bO S n) ν)) := rfl

/-- `(CᵀY)(b) = (Ĉᵀ liftF Y)(c_b)` at the bonds `b ∈ 𝖻^*(𝒪)`, at a setting of the step. -/
lemma cmapT_eq_chatT (hn : n < S.k) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hc : σ.cset = Finset.univ.filter (· ∈ cO S n)) (hbs : ∀ b ∈ bStarO S n, b ∈ σ.bStar) (Y : Fm) {b : Bd}
    (hb : b ∈ bStarO S n) :
    cmapT S n σ Y b.1 b.2 = chatT S n σ.Vref (liftFL S n Y) (lbOf hn b (Set.sdiff_subset hb)) := by
  refine eq_of_ntr_mul fun Z => ?_
  have hX : ∀ μ z, (μ, z) ∉ bStarO S n → deltaB b Z μ z = 0 := fun μ z h => by
    rw [deltaB_apply, if_neg]
    rintro ⟨e1, e2⟩
    exact h (by rw [show ((μ, z) : Bd) = b from Prod.ext e1 e2]; exact hb)
  have hL : ntr (Z * cmapT S n σ Y b.1 b.2) = wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ))
      (liftFL S n (CmapV S n σ.Vref (deltaB b Z))) (liftFL S n Y) := by
    rw [← pF_deltaB, pairForm1_symm, cmapT_spec, pairForm1_symm, Cmap_eq_CmapV_of σ hc hbs _ hX,
      pF_eq_wpair hn _ _ (CmapV_supp hn σ.Vref _)]
  have hR : ntr (Z * chatT S n σ.Vref (liftFL S n Y) (lbOf hn b (Set.sdiff_subset hb))) =
      wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ))
        (chat S n σ.Vref (Pi.single (lbOf hn b (Set.sdiff_subset hb)) Z)) (liftFL S n Y) := by
    rw [← wpair_single, wpair_symm, chatT_spec, wpair_symm]
  rw [hL, hR, chat_apply, formOfDataL_single]

/-- **`eq:unit-form-zero` on the data of the layer `n`** (UF3b): at a setting of the step with `c' = 𝖼(𝒪)` and
`𝖻^*(𝒪) ⊆ b'^*`, for `S ⊆ 𝖻^*(𝒪)`, `Γ_S(𝐔, 0) = 1_SπĈᵀÂĈ1_S`. -/
theorem gammaS_zero_dat (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hc : σ.cset = Finset.univ.filter (· ∈ cO S n))
    (hbs : ∀ b ∈ bStarO S n, b ∈ σ.bStar) {Sb : Set Bd} (hSb : Sb ⊆ bStarO S n) (ν : Dat) :
    GammaS hG S n ΩD U 0 σ Sb ν = restrS S n Sb (projD hG (oldSeq S n)
      (chatT S n σ.Vref (ahat S n hG ΩD U σ.Vref (chat S n σ.Vref (restrS S n Sb ν))))) := by
  have hSbO : Sb ⊆ bO S n := fun b hb => Set.sdiff_subset (hSb hb)
  -- the argument of `C` is supported in `𝖻^*(𝒪)`
  have hX : ∀ μ z, (μ, z) ∉ bStarO S n → formOfDataL S n Sb ν μ z = 0 := fun μ z h =>
    formOfDataL_of_not ν (b := (μ, z)) fun h' => h (hSb h')
  have hÂĈ : ahat S n hG ΩD U σ.Vref (chat S n σ.Vref (restrS S n Sb ν)) =
      liftFL S n (formOp hG S n ΩD U σ.Vref (CmapL σ (formOfDataL S n Sb ν))) := by
    show liftFL S n (formOp hG S n ΩD U σ.Vref (formOfDataL S n (bO S n)
      (liftFL S n (CmapV S n σ.Vref (formOfDataL S n (bO S n) (restrS S n Sb ν)))))) = _
    have hW : formOfDataL S n (bO S n) (liftFL S n (CmapV S n σ.Vref (formOfDataL S n (bO S n)
        (restrS S n Sb ν)))) = CmapV S n σ.Vref (formOfDataL S n (bO S n) (restrS S n Sb ν)) := by
      funext μ z
      rw [formOfDataL_liftFL hn]
      split_ifs with h
      · rfl
      · exact (CmapV_supp hn σ.Vref _ μ z h).symm
    rw [hW, ← formOfDataL_restrS hn hSbO]
    show _ = liftFL S n (formOp hG S n ΩD U σ.Vref (σ.Cmap (formOfDataL S n Sb ν)))
    rw [Cmap_eq_CmapV_of σ hc hbs _ hX]
  funext c
  rw [gammaS_zero_apply, restrS_apply]
  split_ifs with h
  · rw [projD_apply, hÂĈ]
    congr 1
    have hb := h.choose_spec.1
    rw [cmapT_eq_chatT hn σ hc hbs _ (hSb hb), lbOf_eq h.choose_spec.2]
  · rfl

end WalkFamilies
end CoreLean

end
