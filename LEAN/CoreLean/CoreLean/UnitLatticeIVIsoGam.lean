import CoreLean.UnitLatticeIVLandau

/-! # The proof of `thm:unit-lattice`(iv)(b): the unit side and the kernel of the form under the isometries

BALABAN_CORE.tex, l. 7929. The kernel `GamV` at the transported pair is read with `V^{(n)}` the average of the
transported configuration, which is the transport of the average of the configuration only on the cones on which the
transports of the levels hold (`Mpow_config_at`). The unit side reads `V^{(n)}` near `𝖼(𝒪)` and `Γ_{n+1}` only:
* `UnitAgree`, `GamV_agree`: `Q̃`, `C̃`, `C̃^{(2)}`, `q_c`, `h`, `C` at the bonds `c` of `𝖼(𝒪)` read `V^{(n)}` on the bonds
  of `B¹(c)` (`avgM_local`), and `B̃` from the centres of the blocks of `Γ_{n+1}` reads it on the bonds of the blocks
  (`trans_local`); so the form and its kernel are the same at two configurations agreeing there. -/

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedUnit

open RelativeAverage AxialReference AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The objects at one coarse bond read `V` on its blocks only -/

section Local

variable {n : ℕ} [NeZero n]

/-- `C̃^{(2)}(·, ·)(c)` reads `V` on the bonds of `B¹(c)` only (`Ct_local`). -/
lemma Ct2bil_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) (B B' : Form1 N n) :
    Ct2bil V B B' y μ h = Ct2bil V' B B' y μ h := by
  have e : (fun B'' => Ct V B'' y μ h) = fun B'' => Ct V' B'' y μ h := funext fun B'' => Ct_local hn hVV B''
  unfold Ct2bil
  rw [e]

/-- **`B̃(y, x)` reads `V` on the bonds of `B(y)` only** (`trans_local`). -/
lemma Btil_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {V V' : Config N n}
    (hVV : ∀ ν z, Bm y h z → Bm y h (z + unit n ν) → V ν z = V' ν z) (x : BlockPaths.Pts h) :
    Btil V y h x = Btil V' y h x := by
  have h0 : trans V y h x = trans V' y h x := trans_local hn hVV x
  have e : (fun B : Form1 N n => (1 / Complex.I : ℂ) •
      LogM ((trans (moveC V B) y h x * (trans V y h x)⁻¹ : GLN) : Mat)) =
      fun B => (1 / Complex.I : ℂ) • LogM ((trans (moveC V' B) y h x * (trans V' y h x)⁻¹ : GLN) : Mat) := by
    funext B
    rw [h0, trans_local (V := moveC V B) (V' := moveC V' B) hn
      (fun ν z hz hz' => by simp only [moveC, hVV ν z hz hz']) x]
  unfold Btil
  rw [e]

end Local

/-! ### The form and its kernel read `V^{(n)}` near `𝖼(𝒪)` and `Γ_{n+1}` only -/

section Levels

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

/-- **Two configurations of `T^{(n)}` agree where the unit side reads them**: on the bonds of `B¹(c)` for the bonds
`c` of `𝖼(𝒪)`, and on the bonds of the blocks `B(Ly)` of the sites `y` of `Γ_{n+1}`. -/
structure UnitAgree (S : SeqDom) (n : ℕ) (V V' : Config N (nn (hS S) S.mT S.k n)) : Prop where
  room : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n
  coarse : ∀ c ∈ cO S n, ∀ ν z, BondBc (cm (hS S) S.mT S.k n c) (hS S) c.1 ν z → V ν z = V' ν z
  centres : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
    ∀ ν z, Bm (up (hS S) S.mT S.k n y) (hS S) z →
      Bm (up (hS S) S.mT S.k n y) (hS S) (z + unit _ ν) → V ν z = V' ν z

variable {S : SeqDom} {n : ℕ} {V V' : Config N (nn (hS S) S.mT S.k n)}

/-- `h` at two agreeing configurations, for data agreeing on `𝖼(𝒪)`. -/
lemma hmapV_congr (hA : UnitAgree S n V V') {D D' : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat}
    (hD : ∀ c ∈ cO S n, D c = D' c) : hmapV S n V D = hmapV S n V' D' := by
  classical
  unfold hmapV
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c ∈ cO S n := (Finset.mem_filter.1 hc).2
  rw [qc_local hA.room (hA.coarse c hc'), hD c hc']

/-- `C` at two agreeing configurations. -/
lemma CmapV_agree (hA : UnitAgree S n V V') (B : Form1 N (nn (hS S) S.mT S.k n)) :
    CmapV S n V B = CmapV S n V' B := by
  have e : hmapV S n V (fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
      Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B)) =
      hmapV S n V' (fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
        Qt V' (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B)) :=
    hmapV_congr hA fun c hc => by simp only [Qt_local hA.room (hA.coarse c hc)]
  unfold CmapV
  rw [e]

/-- `𝐆^{(2)}` at two agreeing configurations. -/
lemma G2bil_agree (hA : UnitAgree S n V V') (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    G2bil S n V B B' = G2bil S n V' B B' := by
  classical
  unfold G2bil
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x _ => ?_
  rw [Btil_local hA.room (hA.centres y (Finset.mem_filter.1 hy).2) x]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The form at two agreeing configurations**. -/
theorem unitBilV_agree (hA : UnitAgree S n V V') (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBilV hG S n ΩD U J V B B' = unitBilV hG S n ΩD U J V' B B' := by
  have e : hmapV S n V (fun c => Ct2bil V B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
      hmapV S n V' (fun c => Ct2bil V' B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)) :=
    hmapV_congr hA fun c hc => Ct2bil_local hA.room (hA.coarse c hc) B B'
  unfold unitBilV
  rw [G2bil_agree hA, e]

/-- **The kernel of the form at two agreeing configurations**. -/
theorem GamV_agree (hA : UnitAgree S n V V') (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (Λ : Set (Tor (ellT S.L S.mT))) :
    GamV hG S n ΩD U J V Λ = GamV hG S n ΩD U J V' Λ := by
  ext i j
  simp only [GamV, CmapV_agree hA, unitBilV_agree hG hA]

end Levels

/-! ### The coordinates of the fields of `𝖻^*(Λ)` with values in `𝔤^c` -/

section CoordGen

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The expansion in the basis of `𝔤`, on `𝔤^c`**: `Y = Σ_a tr(e_a^*Y)e_a` for `Y ∈ 𝔤^c` (both sides are complex
linear in `Y = A + iB`, `A, B ∈ 𝔤`, and `sum_ntr_smul_hsBasis` holds on `𝔤`). -/
lemma sum_ntr_smul_hsBasis_lieC {Y : Mat} (hY : Y ∈ G.lieC) :
    ∑ a, ntr (((hsBasis hG a : ↥(lieSub hG)) : Mat)ᴴ * Y) • ((hsBasis hG a : ↥(lieSub hG)) : Mat) = Y := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hY
  have e : ∀ a, ntr (((hsBasis hG a : ↥(lieSub hG)) : Mat)ᴴ * (A + Complex.I • B)) •
      ((hsBasis hG a : ↥(lieSub hG)) : Mat) =
      ntr (((hsBasis hG a : ↥(lieSub hG)) : Mat)ᴴ * A) • ((hsBasis hG a : ↥(lieSub hG)) : Mat) +
        Complex.I • (ntr (((hsBasis hG a : ↥(lieSub hG)) : Mat)ᴴ * B) • ((hsBasis hG a : ↥(lieSub hG)) : Mat)) :=
    fun a => by rw [Matrix.mul_add, Matrix.mul_smul, ntr_add', ntr_smul, add_smul, mul_smul]
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, ← Finset.smul_sum, sum_ntr_smul_hsBasis hG hA,
    sum_ntr_smul_hsBasis hG hB]

/-- **The expansion of a field of `𝖻^*(Λ)` in the coordinate fields**: a form vanishing off `𝖻^*(Λ)` with values in
`𝔤^c` is `Σ_i tr(e_{a_i}^*X(b_i))δ_{b_i}(e_{a_i})`. -/
lemma sum_coord_smul_fldO (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT))) (X : Form1 N (nn (hS S) S.mT S.k n))
    (hX : ∀ ν z, X ν z ∈ G.lieC) (hXs : ∀ ν z, (ν, z) ∉ bStarOL S n Λ → X ν z = 0) :
    ∑ i : IdxO hG S n Λ, ntr (((hsBasis hG i.2 : ↥(lieSub hG)) : Mat)ᴴ * X i.1.1.1 i.1.1.2) • fldO hG S n Λ i =
      X := by
  classical
  funext ν z
  simp only [Finset.sum_apply, Pi.smul_apply, fldO, deltaB_apply, smul_ite, smul_zero]
  rw [Fintype.sum_prod_type]
  by_cases hb : (ν, z) ∈ bStarOL S n Λ
  · rw [Finset.sum_eq_single (⟨(ν, z), hb⟩ : {b // b ∈ bStarOL S n Λ})]
    · simp only [eq_self_iff_true, and_self, ↓reduceIte]
      exact sum_ntr_smul_hsBasis_lieC hG (hX ν z)
    · intro b _ hne
      refine Finset.sum_eq_zero fun a _ => if_neg fun h => hne (Subtype.ext ?_)
      exact (Prod.ext h.1 h.2).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hXs ν z hb]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => if_neg ?_
    rintro ⟨rfl, rfl⟩
    exact hb b.2

/-- The coordinate matrix of the identity. -/
lemma coordMat_id (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT))) :
    coordMat hG S n Λ Λ (fun B => B) = 1 := by
  ext i j
  show ntr (((hsBasis hG i.2 : ↥(lieSub hG)) : Mat)ᴴ *
      deltaB j.1.1 ((hsBasis hG j.2 : ↥(lieSub hG)) : Mat) i.1.1.1 i.1.1.2) =
    (1 : Matrix (IdxO hG S n Λ) (IdxO hG S n Λ) ℂ) i j
  rw [deltaB_apply, Matrix.one_apply]
  by_cases h1 : i.1 = j.1
  · have h1' : i.1.1 = j.1.1 := congrArg Subtype.val h1
    rw [if_pos ⟨by rw [h1'], by rw [h1']⟩,
      ntr_conjTranspose_mul_of_lie (hsBasis hG i.2).2 (hsBasis hG j.2).2, hsBasis_orthonormal]
    by_cases h2 : i.2 = j.2
    · rw [if_pos h2, if_pos (Prod.ext h1 h2)]
      simp
    · rw [if_neg h2, if_neg fun h => h2 (congrArg Prod.snd h)]
      simp
  · rw [if_neg fun h => h1 (Subtype.ext (Prod.ext h.1 h.2)), if_neg fun h => h1 (congrArg Prod.fst h),
      Matrix.mul_zero]
    simp [ntr]

/-- **The columns of `coordMat`**: when `T` maps the coordinate fields of `Λ` to forms vanishing off `𝖻^*(Λ')` with
values in `𝔤^c`, `T(δ_{b_j}e_{a_j}) = Σ_i R(i, j)δ_{b_i}e_{a_i}`. -/
lemma sum_coordMat_smul_fldO' (S : SeqDom) (n : ℕ) (Λ Λ' : Set (Tor (ellT S.L S.mT)))
    (T : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n))
    (hT : ∀ j ν z, T (fldO hG S n Λ j) ν z ∈ G.lieC)
    (hTs : ∀ j ν z, (ν, z) ∉ bStarOL S n Λ' → T (fldO hG S n Λ j) ν z = 0) (j : IdxO hG S n Λ) :
    ∑ i, coordMat hG S n Λ Λ' T i j • fldO hG S n Λ' i = T (fldO hG S n Λ j) :=
  sum_coord_smul_fldO hG S n Λ' _ (hT j) (hTs j)

/-- **The product of coordinate matrices** is the coordinate matrix of the composite, the first map sending the
coordinate fields of `Λ` to fields of `𝖻^*(Λ')` with values in `𝔤^c` and the second linear. -/
lemma coordMat_mul (S : SeqDom) (n : ℕ) (Λ Λ' Λ'' : Set (Tor (ellT S.L S.mT)))
    (T₁ : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n))
    (T₂ : Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] Form1 N (nn (hS S) S.mT S.k n))
    (hT : ∀ j ν z, T₁ (fldO hG S n Λ j) ν z ∈ G.lieC)
    (hTs : ∀ j ν z, (ν, z) ∉ bStarOL S n Λ' → T₁ (fldO hG S n Λ j) ν z = 0) :
    coordMat hG S n Λ' Λ'' T₂ * coordMat hG S n Λ Λ' T₁ = coordMat hG S n Λ Λ'' (fun B => T₂ (T₁ B)) := by
  ext k j
  rw [Matrix.mul_apply]
  show _ = ntr (((hsBasis hG k.2 : ↥(lieSub hG)) : Mat)ᴴ * T₂ (T₁ (fldO hG S n Λ j)) k.1.1.1 k.1.1.2)
  rw [← sum_coordMat_smul_fldO' hG S n Λ Λ' T₁ hT hTs j, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mul_sum, Matrix.mul_smul, ntr_sum, ntr_smul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [NeZero N] in
/-- The symmetrised kernel conjugated by a rectangular `R`: `(RᵀΓR)(j, k)` with `Γ(i, l) = ½(F(i, l) + F(l, i))`. -/
lemma conjT_sym_sum {ι κ : Type*} [Fintype ι] (R : Matrix ι κ ℂ) (F : ι → ι → ℂ) (j k : κ) :
    ((∑ i, ∑ l, R i j * R l k * F i l) + ∑ i, ∑ l, R i k * R l j * F i l) / 2 =
      (R.transpose * Matrix.of (fun i l => (F i l + F l i) / 2) * R) j k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  have h2 : ∑ i, ∑ l, R i k * R l j * F i l = ∑ i, ∑ l, R l k * R i j * F l i := Finset.sum_comm
  calc _ = ∑ i, ∑ l, (R i j * R l k * F i l + R l k * R i j * F l i) / 2 := by
          rw [h2, ← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ l, ∑ i, (R i j * R l k * F i l + R l k * R i j * F l i) / 2 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

omit [NeZero N] in
/-- **The inverse of `AMB` for invertible rectangular `A`, `B`**: `(AMB)⁻¹ = B'M⁻¹A'` with `A'`, `B'` the inverses;
when `M` is not invertible, neither is `AMB` (`M = A'(AMB)B'`), and both sides vanish. -/
lemma inv_conj_rect {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (A : Matrix m l ℂ) (A' : Matrix l m ℂ) (B : Matrix l m ℂ) (B' : Matrix m l ℂ)
    (hA : A * A' = 1) (hA' : A' * A = 1) (hB : B * B' = 1) (M : Matrix l l ℂ) :
    (A * M * B)⁻¹ = B' * M⁻¹ * A' := by
  by_cases hM : IsUnit M.det
  · apply Matrix.inv_eq_right_inv
    calc A * M * B * (B' * M⁻¹ * A') = A * M * (B * B') * M⁻¹ * A' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB, Matrix.mul_one, Matrix.mul_assoc A M, Matrix.mul_nonsing_inv _ hM, Matrix.mul_one, hA]
  · have hN : ¬ IsUnit (A * M * B).det := by
      intro hN
      apply hM
      refine Matrix.isUnit_det_of_right_inverse (B := B * (A * M * B)⁻¹ * A) ?_
      calc M * (B * (A * M * B)⁻¹ * A) = A' * (A * M * B) * (A * M * B)⁻¹ * A := by
            simp only [← Matrix.mul_assoc, hA', Matrix.one_mul]
        _ = 1 := by rw [Matrix.mul_assoc A', Matrix.mul_nonsing_inv _ hN, Matrix.mul_one, hA']
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hN, Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.mul_zero,
      Matrix.zero_mul]

omit [NeZero N] in
/-- **The inverse of a kernel transported by an invertible rectangular `R`**: `RᵀMR = Γ` gives `M = R'ᵀΓR'` with
`R'` the inverse of `R`, so `M⁻¹ = RΓ⁻¹Rᵀ` (`inv_conj_rect`). -/
lemma inv_of_conjT_eq {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (R : Matrix m l ℂ) (Rinv : Matrix l m ℂ) (h1 : R * Rinv = 1) (h2 : Rinv * R = 1) (M : Matrix m m ℂ)
    (Γ : Matrix l l ℂ) (hM : R.transpose * M * R = Γ) : M⁻¹ = R * Γ⁻¹ * R.transpose := by
  have hM' : M = Rinv.transpose * Γ * Rinv := by
    rw [← hM]
    calc M = (R * Rinv).transpose * M * (R * Rinv) := by
          rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = Rinv.transpose * (R.transpose * M * R) * Rinv := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
  rw [hM']
  exact inv_conj_rect Rinv.transpose R.transpose Rinv R (by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one])
    (by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]) h2 Γ

end CoordGen

end RetainedUnit

namespace RetainedSmallField
namespace SignedPerm

open AverageHolo LatticePaths MultiscaleAverages RelativeAverage Lattices SequenceAverages RetainedGauge
  SequenceIndex

variable {N : ℕ} (P : SignedPerm)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The function of `B` on the bonds of the layers, and the form, under the isometries -/

section EmbB

/-- The value of `embB` at the bond of the layers which carries a bond `b` of `𝖻(𝒪)`. -/
lemma embB_at (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) (B : Form1 N (nn (hS S) S.mT S.k n))
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ RetainedUnit.bO S n) (c : LBond (RetainedUnit.oldSeq S n))
    (hc : ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) :
    RetainedUnit.embB S n B c = (((c.ac : ℝ) : ℂ))⁻¹ • B b.1 b.2 := by
  classical
  have hex : ∃ b ∈ RetainedUnit.bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 :=
    ⟨b, hb, hc⟩
  unfold RetainedUnit.embB
  rw [dif_pos hex]
  have e : ((n, levelPoint S n hex.choose.2, hex.choose.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
      (n, levelPoint S n b.2, b.1) := hex.choose_spec.2.trans hc.symm
  have e2 : levelPoint S n hex.choose.2 = levelPoint S n b.2 := congrArg (fun q => q.2.1) e
  have e3 : hex.choose.1 = b.1 := congrArg (fun q => q.2.2) e
  rw [e3, levelPoint_injective S hn e2]

/-- `embB` vanishes at the bonds of the layers which carry no bond of `𝖻(𝒪)`. -/
lemma embB_off (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n)) (c : LBond (RetainedUnit.oldSeq S n))
    (hc : ¬ ∃ b ∈ RetainedUnit.bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) :
    RetainedUnit.embB S n B c = 0 := by
  classical
  unfold RetainedUnit.embB
  rw [dif_neg hc]

/-- The image of the bond of the layers carrying `b ∈ 𝖻(𝒪)` carries the image of `b`. -/
lemma lbImg_of (S : SeqDom) (n : ℕ) (hnk : n ≤ S.k) {t : Site (SequenceAverages.N0 (RetainedUnit.oldSeq S n))}
    (hd : P.IsoData (RetainedUnit.oldSeq S n) n t) (c : LBond (RetainedUnit.oldSeq S n))
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hbc : ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) :
    ((n, levelPoint S n (P.bondImg (levelTrans S n t) b).2, (P.bondImg (levelTrans S n t) b).1) :
      ℕ × Tor (ellT S.L S.mT) × Fin 4) = (P.lbEquiv (RetainedUnit.oldSeq S n) hd c).1 := by
  obtain ⟨⟨j, y, μ⟩, hcl⟩ := c
  obtain ⟨h1, h23⟩ := Prod.mk.inj hbc
  obtain ⟨h2, h3⟩ := Prod.mk.inj h23
  subst h1 h2 h3
  show _ = (n, levelPoint S n (P.bondImg (levelTrans S n t) (b.1, crd S n (levelPoint S n b.2))).2,
    (P.bondImg (levelTrans S n t) (b.1, crd S n (levelPoint S n b.2))).1)
  rw [RetainedInteriorStraddling.levelCoordinates S hnk, Prod.mk.eta]

/-- The coefficient of the transport at the bond of the layers carrying `b ∈ 𝖻(𝒪)`: `-Ad_{Mⁿ(W)(b)⁻¹}` if the
direction of `b` is reflected. -/
lemma coefM_of (S : SeqDom) (n : ℕ) (hnk : n ≤ S.k) (W : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (c : LBond (RetainedUnit.oldSeq S n)) {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hbc : ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) (X : Mat) :
    P.coefM (RetainedUnit.oldSeq S n) W c X =
      if P.neg b.1 then -Ad ((RetainedUnit.Vq (hS S) S.mT S.k W n) b.1 b.2)⁻¹ X else X := by
  obtain ⟨⟨j, y, μ⟩, hcl⟩ := c
  obtain ⟨h1, h23⟩ := Prod.mk.inj hbc
  obtain ⟨h2, h3⟩ := Prod.mk.inj h23
  subst h1 h2 h3
  show (if P.neg b.1 then -Ad ((RetainedUnit.Vq (hS S) S.mT S.k W n) b.1 (crd S n (levelPoint S n b.2)))⁻¹ X
    else X) = _
  rw [RetainedInteriorStraddling.levelCoordinates S hnk]

/-- A bond of the layers whose image carries a bond of `𝖻(𝒪)` carries a bond of `𝖻(𝒪)` (`bO_iso`). -/
lemma embB_pre (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k) {t : Site (SequenceAverages.N0 (RetainedUnit.oldSeq S n))}
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (hd : P.IsoData (RetainedUnit.oldSeq S n) n t) (c : LBond (RetainedUnit.oldSeq S n))
    {b' : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb' : b' ∈ RetainedUnit.bO S n)
    (e : ((n, levelPoint S n b'.2, b'.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
      (P.lbEquiv (RetainedUnit.oldSeq S n) hd c).1) :
    ∃ b ∈ RetainedUnit.bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 := by
  have hnk : n ≤ S.k := by omega
  obtain ⟨⟨j, y, μ⟩, hcl⟩ := c
  have e' : ((n, levelPoint S n b'.2, b'.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
      (j, levelPoint S j (P.bondImg (levelTrans S j t) (μ, crd S j y)).2,
        (P.bondImg (levelTrans S j t) (μ, crd S j y)).1) := e
  obtain ⟨h1, h23⟩ := Prod.mk.inj e'
  obtain ⟨e2, e3⟩ := Prod.mk.inj h23
  subst h1
  have hbb : b' = P.bondImg (levelTrans S n t) (μ, crd S n y) := Prod.ext e3 (levelPoint_injective S hnk e2)
  rw [hbb] at hb'
  exact ⟨(μ, crd S n y), (P.bO_iso S hn t ht hΩ _).1 hb',
    congrArg (fun x : Tor (ellT S.L S.mT) => ((n, x, μ) : ℕ × Tor (ellT S.L S.mT) × Fin 4))
      (levelPoint_crd S hnk hcl.2.1)⟩

/-- **`B` as a function on the bonds of the layers is transported**: `embB(B') = isoLB(embB B)` for the transport
`B'` of `B` at `V^{(n)} = Mⁿ(W)`: the bonds of `𝖻(𝒪)` are permuted (`bO_iso`), the bond of the layers carrying the
image of `b` is the image of the bond carrying `b`, and at a reflected bond both sides are `-Ad_{Mⁿ(W)(b)⁻¹}` of the
value at `b` (`isoForm_at_bondImg`). -/
theorem embB_iso (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k)
    {t : Site (SequenceAverages.N0 (RetainedUnit.oldSeq S n))}
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (hd : P.IsoData (RetainedUnit.oldSeq S n) n t) (W : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (B : Form1 N (nn (hS S) S.mT S.k n)) :
    RetainedUnit.embB S n (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n) B) =
      P.isoLB (RetainedUnit.oldSeq S n) hd W (RetainedUnit.embB S n B) := by
  classical
  have hnk : n ≤ S.k := by omega
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv (RetainedUnit.oldSeq S n) hd).surjective c'
  rw [P.isoLB_img (RetainedUnit.oldSeq S n) hd W (RetainedUnit.embB S n B) c,
    P.lbVal_eq (RetainedUnit.oldSeq S n) W (RetainedUnit.embB S n B) c]
  have hac : (P.lbEquiv (RetainedUnit.oldSeq S n) hd c).ac = c.ac := rfl
  by_cases hc : ∃ b ∈ RetainedUnit.bO S n,
      ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1
  · obtain ⟨b, hb, hbc⟩ := hc
    have hb' := (P.bO_iso S hn t ht hΩ b).2 hb
    rw [embB_at S n hnk _ hb' _ (P.lbImg_of S n hnk hd c hbc), embB_at S n hnk B hb c hbc, hac,
      P.isoForm_at_bondImg, P.coefM_smul (RetainedUnit.oldSeq S n) W c, P.coefM_of S n hnk W c hbc]
  · have hc' : ¬ ∃ b ∈ RetainedUnit.bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
        (P.lbEquiv (RetainedUnit.oldSeq S n) hd c).1 := fun ⟨_, hb', e⟩ => hc (P.embB_pre S n hn ht hΩ hd c hb' e)
    rw [embB_off S n _ _ hc', embB_off S n B c hc, P.coefM_zero (RetainedUnit.oldSeq S n) W c]

end EmbB

section Form

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The form is invariant under the isometries** (BALABAN_CORE.tex l. 7929): at the transported pair
`(rW, J')` with `V^{(n)}` the transport of `Mⁿ(W)`, `⟨B'₁, Δ^{(n)}B'₂⟩ = ⟨B₁, Δ^{(n)}B₂⟩` for the transports `B'_i`
of `B_i` (`embB_iso`, `firstOpGen_config`, `pairLB_isoLB`; `hmapV_Ct2bil_config`, `H1_config`, `pairForm1_isoForm`;
`G2bil_config`). -/
theorem unitBilV_config (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k)
    {t : Site (SequenceAverages.N0 (RetainedUnit.oldSeq S n))}
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (hd : P.IsoData (RetainedUnit.oldSeq S n) n t) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD)
    (W : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (hM : ∀ c, mLB (RetainedUnit.oldSeq S n) W c ∈ G.complexified) (hs : P.SeqIso (RetainedUnit.oldSeq S n) hd W)
    (hB : P.BseqIso (RetainedUnit.oldSeq S n) hd W) (hW : ∀ μ x, W μ x ∈ G.complexified)
    (Jf : Form1 N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (hl : ∀ c ∈ RetainedUnit.cO S n, P.neg c.1 = true → ∀ x Γ Γ',
      ‖(((P.config (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)).hol (lpath (P.cNeg (levelTrans S n t)
        (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) (P.σ c.1) (2 * hS S + 1) (BlockPaths.offP (hS S))
        (BlockPaths.ordG (hS S)) x Γ Γ') : GLN) : Mat) - 1‖ < 1 / 4)
    (hg : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt (RetainedUnit.Vq (hS S) S.mT S.k W n) (up (hS S) S.mT S.k n y) (hS S) ∧
        GoodAt (P.config (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n))
          (P.apply (up (hS S) S.mT S.k n y) + levelTrans S n t) (hS S))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    RetainedUnit.unitBilV hG S n ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
        (P.config (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n))
        (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n) B)
        (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n) B') =
      RetainedUnit.unitBilV hG S n ΩD W Jf (RetainedUnit.Vq (hS S) S.mT S.k W n) B B' := by
  unfold RetainedUnit.unitBilV RetainedUnit.firstOp
  rw [P.hmapV_Ct2bil_config S hn t ht hΩ _ hl B B', P.embB_iso S n hn ht hΩ hd W,
    P.embB_iso S n hn ht hΩ hd W, P.embB_iso S n hn ht hΩ hd W, P.G2bil_config S hn t ht hΩ _ hg B B',
    LinearMap.sub_apply, LinearMap.sub_apply,
    P.firstOpGen_config hG (RetainedUnit.oldSeq S n) hd ΩD hΩD W hM hs hB hW Jf (RetainedUnit.embB S n B'),
    P.pairLB_isoLB (RetainedUnit.oldSeq S n) hd W,
    P.H1_config hG (RetainedUnit.oldSeq S n) hd ΩD hΩD W hM hs hB hW Jf,
    P.pairForm1_isoForm t W (PairConcrete.aC (RetainedUnit.oldSeq S n))]

end Form

/-! ### The coordinates of the step under the isometries -/

section Coord

open RetainedUnit (hsBasis lieSub)

/-- `z ↦ Pz` is injective on the torus. -/
lemma applyT_inj' {p : ℝ} : Function.Injective (P.applyT (p := p)) := by
  intro z w h
  funext μ
  have e := congrFun h (P.σ μ)
  simp only [applyT, Equiv.symm_apply_apply] at e
  split_ifs at e
  · exact neg_inj.1 e
  · exact e

/-- A point of the level `n` lies in the image `rΛ` exactly when its preimage lies in `Λ`. -/
lemma mem_image_iso (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (Λ : Set (Tor (ellT S.L S.mT))) (x : Site (nn (hS S) S.mT S.k n)) :
    levelPoint S n (P.apply x + levelTrans S n t) ∈ (fun z => P.applyT z + S.ef t) '' Λ ↔
      levelPoint S n x ∈ Λ := by
  rw [P.levelPoint_iso S (Nat.le_succ n) hn t ht x]
  exact (show Function.Injective fun z : Tor (ellT S.L S.mT) => P.applyT z + S.ef t from
    fun a b h => P.applyT_inj' (add_right_cancel h)).mem_set_image

/-- **`𝖻^*(Λ)` is carried onto `𝖻^*(rΛ)`** (`bStarO_iso`; the ends of the image are the images of the ends). -/
lemma bStarOL_iso (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (Λ : Set (Tor (ellT S.L S.mT))) (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) :
    P.bondImg (levelTrans S n t) b ∈ RetainedUnit.bStarOL S n ((fun z => P.applyT z + S.ef t) '' Λ) ↔
      b ∈ RetainedUnit.bStarOL S n Λ := by
  simp only [RetainedUnit.bStarOL, Finset.mem_filter, Finset.mem_univ, true_and, P.bStarO_iso S hn t ht hΩ b]
  refine and_congr_right fun _ => ?_
  rcases P.bondImg_ends (levelTrans S n t) b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1, P.mem_image_iso S hn t ht, P.mem_image_iso S hn t ht]
  · rw [h2, h1, P.mem_image_iso S hn t ht, P.mem_image_iso S hn t ht, and_comm]

/-- The inverse transport of a form supported on the image of a bond. -/
lemma isoFormCLE_symm_deltaB {m : ℕ} [NeZero m] (t : Site m) (V : Config N m) (b : Fin 4 × Site m) (Z : Mat) :
    (P.isoFormCLE t V).symm (RetainedUnit.deltaB (P.bondImg t b) Z) =
      RetainedUnit.deltaB b (if P.neg b.1 then -Ad (V b.1 b.2) Z else Z) := by
  apply (P.isoFormCLE t V).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, isoFormCLE_apply, P.isoForm_deltaB]
  congr 1
  split_ifs <;> simp only [Ad_neg, neg_neg, Ad_inv_Ad]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The transported coordinate fields of `Λ` are fields of `𝖻^*(rΛ)` with values in `𝔤^c`** (`isoForm_deltaB`,
`bStarOL_iso`; `V^{(n)}` with values in `G^c` on `𝖻^*(𝒪)`). -/
lemma isoForm_fldO_mem (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (V : Config N (nn (hS S) S.mT S.k n)) (hV : ∀ b ∈ RetainedUnit.bStarO S n, V b.1 b.2 ∈ G.complexified)
    (Λ : Set (Tor (ellT S.L S.mT))) (j : RetainedUnit.IdxO hG S n Λ) :
    (∀ ν z, RetainedUnit.isoForm P (levelTrans S n t) V (RetainedUnit.fldO hG S n Λ j) ν z ∈ G.lieC) ∧
    (∀ ν z, (ν, z) ∉ RetainedUnit.bStarOL S n ((fun z => P.applyT z + S.ef t) '' Λ) →
      RetainedUnit.isoForm P (levelTrans S n t) V (RetainedUnit.fldO hG S n Λ j) ν z = 0) := by
  have hb' := (P.bStarOL_iso S hn t ht hΩ Λ j.1.1).2 j.1.2
  have hbO : j.1.1 ∈ RetainedUnit.bStarO S n := RetainedUnit.mem_bStarO_of_idxO hG j
  have he : ((hsBasis hG j.2 : ↥(lieSub hG)) : Mat) ∈ G.lieC := GaugeGroup.lie_subset_lieC (hsBasis hG j.2).2
  have e := P.isoForm_deltaB (levelTrans S n t) V j.1.1 ((hsBasis hG j.2 : ↥(lieSub hG)) : Mat)
  refine ⟨fun ν z => ?_, fun ν z hνz => ?_⟩
  · show RetainedUnit.isoForm P (levelTrans S n t) V
      (RetainedUnit.deltaB j.1.1 ((hsBasis hG j.2 : ↥(lieSub hG)) : Mat)) ν z ∈ G.lieC
    rw [e, RetainedUnit.deltaB_apply]
    split_ifs
    · exact AverageHolo.lieC_neg (GaugeGroup.Ad_mem_lieC hG (inv_mem (hV _ hbO)) he)
    · exact he
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · show RetainedUnit.isoForm P (levelTrans S n t) V
      (RetainedUnit.deltaB j.1.1 ((hsBasis hG j.2 : ↥(lieSub hG)) : Mat)) ν z = 0
    rw [e, RetainedUnit.deltaB_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hνz hb'

/-- **The inverse transports of the coordinate fields of `rΛ` are fields of `𝖻^*(Λ)` with values in `𝔤^c`**. -/
lemma isoFormCLE_symm_fldO_mem (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (V : Config N (nn (hS S) S.mT S.k n)) (hV : ∀ b ∈ RetainedUnit.bStarO S n, V b.1 b.2 ∈ G.complexified)
    (Λ : Set (Tor (ellT S.L S.mT))) (i : RetainedUnit.IdxO hG S n ((fun z => P.applyT z + S.ef t) '' Λ)) :
    (∀ ν z, (P.isoFormCLE (levelTrans S n t) V).symm (RetainedUnit.fldO hG S n _ i) ν z ∈ G.lieC) ∧
    (∀ ν z, (ν, z) ∉ RetainedUnit.bStarOL S n Λ →
      (P.isoFormCLE (levelTrans S n t) V).symm (RetainedUnit.fldO hG S n _ i) ν z = 0) := by
  classical
  obtain ⟨b, hbi⟩ : ∃ b, P.bondImg (levelTrans S n t) b = i.1.1 :=
    ⟨(P.bondEquiv (levelTrans S n t)).symm i.1.1, (P.bondEquiv (levelTrans S n t)).apply_symm_apply i.1.1⟩
  have hb : b ∈ RetainedUnit.bStarOL S n Λ := (P.bStarOL_iso S hn t ht hΩ Λ b).1 (hbi ▸ i.1.2)
  have hbO : b ∈ RetainedUnit.bStarO S n := by
    have h := hb
    simp only [RetainedUnit.bStarOL, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1
  have he : ((hsBasis hG i.2 : ↥(lieSub hG)) : Mat) ∈ G.lieC := GaugeGroup.lie_subset_lieC (hsBasis hG i.2).2
  have e : (P.isoFormCLE (levelTrans S n t) V).symm (RetainedUnit.fldO hG S n _ i) =
      RetainedUnit.deltaB b (if P.neg b.1 then -Ad (V b.1 b.2) ((hsBasis hG i.2 : ↥(lieSub hG)) : Mat)
        else ((hsBasis hG i.2 : ↥(lieSub hG)) : Mat)) := by
    rw [← P.isoFormCLE_symm_deltaB (levelTrans S n t) V b, hbi]
    rfl
  rw [e]
  refine ⟨fun ν z => ?_, fun ν z hνz => ?_⟩
  · rw [RetainedUnit.deltaB_apply]
    split_ifs
    · exact AverageHolo.lieC_neg (GaugeGroup.Ad_mem_lieC hG (hV _ hbO) he)
    · exact he
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · rw [RetainedUnit.deltaB_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hνz hb

/-- **The matrix of the transport is invertible**: its inverse is the matrix of the inverse transport
(`coordMat_mul`, `coordMat_id`). -/
theorem coordMat_iso_inv (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (t : Site (SequenceAverages.N0 S))
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (V : Config N (nn (hS S) S.mT S.k n)) (hV : ∀ b ∈ RetainedUnit.bStarO S n, V b.1 b.2 ∈ G.complexified)
    (Λ : Set (Tor (ellT S.L S.mT))) :
    RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
        (RetainedUnit.isoForm P (levelTrans S n t) V) *
      RetainedUnit.coordMat hG S n ((fun z => P.applyT z + S.ef t) '' Λ) Λ
        (P.isoFormCLE (levelTrans S n t) V).symm = 1 ∧
    RetainedUnit.coordMat hG S n ((fun z => P.applyT z + S.ef t) '' Λ) Λ
        (P.isoFormCLE (levelTrans S n t) V).symm *
      RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
        (RetainedUnit.isoForm P (levelTrans S n t) V) = 1 := by
  constructor
  · have h := RetainedUnit.coordMat_mul hG S n ((fun z => P.applyT z + S.ef t) '' Λ) Λ
      ((fun z => P.applyT z + S.ef t) '' Λ) (P.isoFormCLE (levelTrans S n t) V).symm
      (P.isoFormL (levelTrans S n t) V).toLinearMap
      (fun i => (P.isoFormCLE_symm_fldO_mem hG S hn t ht hΩ V hV Λ i).1)
      (fun i => (P.isoFormCLE_symm_fldO_mem hG S hn t ht hΩ V hV Λ i).2)
    have e : RetainedUnit.coordMat hG S n ((fun z => P.applyT z + S.ef t) '' Λ) ((fun z => P.applyT z + S.ef t) '' Λ)
        (fun B => (P.isoFormL (levelTrans S n t) V).toLinearMap ((P.isoFormCLE (levelTrans S n t) V).symm B)) = 1 := by
      rw [← RetainedUnit.coordMat_id hG S n ((fun z => P.applyT z + S.ef t) '' Λ)]
      congr 1
      funext B
      exact (P.isoFormCLE (levelTrans S n t) V).apply_symm_apply B
    exact h.trans e
  · have h := RetainedUnit.coordMat_mul hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ) Λ
      (RetainedUnit.isoForm P (levelTrans S n t) V)
      (P.isoFormCLE (levelTrans S n t) V).symm.toLinearEquiv.toLinearMap
      (fun j => (P.isoForm_fldO_mem hG S hn t ht hΩ V hV Λ j).1)
      (fun j => (P.isoForm_fldO_mem hG S hn t ht hΩ V hV Λ j).2)
    have e : RetainedUnit.coordMat hG S n Λ Λ (fun B => (P.isoFormCLE (levelTrans S n t) V).symm.toLinearEquiv.toLinearMap
        (RetainedUnit.isoForm P (levelTrans S n t) V B)) = 1 := by
      rw [← RetainedUnit.coordMat_id hG S n Λ]
      congr 1
      funext B
      exact (P.isoFormCLE (levelTrans S n t) V).symm_apply_apply B
    exact h.trans e

end Coord

section Kernel

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The kernel of the form is transported** (`thm:unit-lattice`(iv)(b) at the level of the form): with `R` the
matrix of the transport `B ↦ B'` of the fields of `T^{(n)}` at `V^{(n)} = Mⁿ(W)` and `V^{(n)}` at the transported
pair its transport, `RᵀΓ'R = Γ`. The transported coordinate field of `Λ` expands in those of `rΛ` with the column of
`R` (`sum_coordMat_smul_fldO'`), `C` is transported (`CmapV_config`), the form invariant (`unitBilV_config`), and the
form bilinear (`bilin_sum_sum`, `conjT_sym_sum`). -/
theorem GamV_config (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k)
    {t : Site (SequenceAverages.N0 (RetainedUnit.oldSeq S n))}
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (hd : P.IsoData (RetainedUnit.oldSeq S n) n t) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD)
    (W : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (hM : ∀ c, mLB (RetainedUnit.oldSeq S n) W c ∈ G.complexified) (hs : P.SeqIso (RetainedUnit.oldSeq S n) hd W)
    (hB : P.BseqIso (RetainedUnit.oldSeq S n) hd W) (hW : ∀ μ x, W μ x ∈ G.complexified)
    (Jf : Form1 N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (hl : ∀ c ∈ RetainedUnit.cO S n, P.neg c.1 = true → ∀ x Γ Γ',
      ‖(((P.config (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)).hol (lpath (P.cNeg (levelTrans S n t)
        (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) (P.σ c.1) (2 * hS S + 1) (BlockPaths.offP (hS S))
        (BlockPaths.ordG (hS S)) x Γ Γ') : GLN) : Mat) - 1‖ < 1 / 4)
    (hg : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt (RetainedUnit.Vq (hS S) S.mT S.k W n) (up (hS S) S.mT S.k n y) (hS S) ∧
        GoodAt (P.config (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n))
          (P.apply (up (hS S) S.mT S.k n y) + levelTrans S n t) (hS S))
    (hV : ∀ b ∈ RetainedUnit.bStarO S n, (RetainedUnit.Vq (hS S) S.mT S.k W n) b.1 b.2 ∈ G.complexified)
    (Λ : Set (Tor (ellT S.L S.mT))) :
    (RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
        (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n))).transpose *
      RetainedUnit.GamV hG S n ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
        (P.config (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)) ((fun z => P.applyT z + S.ef t) '' Λ) *
      RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
        (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)) =
      RetainedUnit.GamV hG S n ΩD W Jf (RetainedUnit.Vq (hS S) S.mT S.k W n) Λ := by
  set V := RetainedUnit.Vq (hS S) S.mT S.k W n with hVdef
  set Λ' := (fun z => P.applyT z + S.ef t) '' Λ with hΛ'
  set R := RetainedUnit.coordMat hG S n Λ Λ' (RetainedUnit.isoForm P (levelTrans S n t) V) with hRdef
  have hF : ∀ x y, RetainedUnit.formC hG S n ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
      (P.config (levelTrans S n t) V) (RetainedUnit.isoForm P (levelTrans S n t) V x)
      (RetainedUnit.isoForm P (levelTrans S n t) V y) = RetainedUnit.formC hG S n ΩD W Jf V x y := fun x y => by
    show RetainedUnit.unitBilV hG S n ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
        (P.config (levelTrans S n t) V)
        (RetainedUnit.CmapV S n (P.config (levelTrans S n t) V) (RetainedUnit.isoForm P (levelTrans S n t) V x))
        (RetainedUnit.CmapV S n (P.config (levelTrans S n t) V) (RetainedUnit.isoForm P (levelTrans S n t) V y)) =
      RetainedUnit.unitBilV hG S n ΩD W Jf V (RetainedUnit.CmapV S n V x) (RetainedUnit.CmapV S n V y)
    rw [P.CmapV_config S hn t ht hΩ V hl x, P.CmapV_config S hn t ht hΩ V hl y]
    exact P.unitBilV_config hG S n hn ht hΩ hd ΩD hΩD W hM hs hB hW Jf hl hg _ _
  have hexp : ∀ j, ∑ i, R i j • RetainedUnit.fldO hG S n Λ' i =
      RetainedUnit.isoForm P (levelTrans S n t) V (RetainedUnit.fldO hG S n Λ j) :=
    RetainedUnit.sum_coordMat_smul_fldO' hG S n Λ Λ' _
      (fun j => (P.isoForm_fldO_mem hG S hn t ht hΩ V hV Λ j).1)
      (fun j => (P.isoForm_fldO_mem hG S hn t ht hΩ V hV Λ j).2)
  have hA : ∀ j k, ∑ i, ∑ l, R i j * R l k * RetainedUnit.formC hG S n ΩD (P.config t W)
      (RetainedUnit.isoForm P t W Jf) (P.config (levelTrans S n t) V) (RetainedUnit.fldO hG S n Λ' i)
        (RetainedUnit.fldO hG S n Λ' l) =
      RetainedUnit.formC hG S n ΩD W Jf V (RetainedUnit.fldO hG S n Λ j) (RetainedUnit.fldO hG S n Λ k) :=
    fun j k => by rw [← hF, ← hexp j, ← hexp k, RetainedUnit.bilin_sum_sum]
  have hΓ' : RetainedUnit.GamV hG S n ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
      (P.config (levelTrans S n t) V) Λ' = Matrix.of fun i l =>
        (RetainedUnit.formC hG S n ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
          (P.config (levelTrans S n t) V) (RetainedUnit.fldO hG S n Λ' i) (RetainedUnit.fldO hG S n Λ' l) +
        RetainedUnit.formC hG S n ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
          (P.config (levelTrans S n t) V) (RetainedUnit.fldO hG S n Λ' l) (RetainedUnit.fldO hG S n Λ' i)) / 2 := by
    ext i l
    rfl
  ext j k
  rw [hΓ', ← RetainedUnit.conjT_sym_sum, hA j k, hA k j]
  rfl

/-- **`thm:unit-lattice`(iv)(b) at a pair, given the conditions of the transports**: the matrix `R` of the transport
of the fields of `T^{(n)}` at `Mⁿ(W)` is invertible, `RᵀΓ'R = Γ` and `Γ'⁻¹ = RΓ⁻¹Rᵀ`, the kernel `Γ'` at the
transported pair being read with `V^{(n)} = Mⁿ(rW)`, which agrees with the transport of `Mⁿ(W)` where the unit side
reads it (`GamV_agree`, `GamV_config`, `coordMat_iso_inv`, `inv_of_conjT_eq`). -/
theorem unit_lattice_iv_iso_of (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k)
    {t : Site (SequenceAverages.N0 (RetainedUnit.oldSeq S n))}
    (ht : S.ef t ∈ S.TL (n + 1)) (hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i)
    (hd : P.IsoData (RetainedUnit.oldSeq S n) n t) (ΩD : Set (Tor (ellT S.L S.mT)))
    (hΩD : ∀ z, z ∈ ΩD ↔ P.applyT z + S.ef t ∈ ΩD)
    (W : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (hM : ∀ c, mLB (RetainedUnit.oldSeq S n) W c ∈ G.complexified) (hs : P.SeqIso (RetainedUnit.oldSeq S n) hd W)
    (hB : P.BseqIso (RetainedUnit.oldSeq S n) hd W) (hW : ∀ μ x, W μ x ∈ G.complexified)
    (Jf : Form1 N (SequenceAverages.N0 (RetainedUnit.oldSeq S n)))
    (hl : ∀ c ∈ RetainedUnit.cO S n, P.neg c.1 = true → ∀ x Γ Γ',
      ‖(((P.config (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)).hol (lpath (P.cNeg (levelTrans S n t)
        (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) (P.σ c.1) (2 * hS S + 1) (BlockPaths.offP (hS S))
        (BlockPaths.ordG (hS S)) x Γ Γ') : GLN) : Mat) - 1‖ < 1 / 4)
    (hg : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt (RetainedUnit.Vq (hS S) S.mT S.k W n) (up (hS S) S.mT S.k n y) (hS S) ∧
        GoodAt (P.config (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n))
          (P.apply (up (hS S) S.mT S.k n y) + levelTrans S n t) (hS S))
    (hV : ∀ b ∈ RetainedUnit.bStarO S n, (RetainedUnit.Vq (hS S) S.mT S.k W n) b.1 b.2 ∈ G.complexified)
    (hA : RetainedUnit.UnitAgree S n (RetainedUnit.Vq (hS S) S.mT S.k (P.config t W) n)
      (P.config (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)))
    (Λ : Set (Tor (ellT S.L S.mT))) :
    (∃ Rinv : Matrix (RetainedUnit.IdxO hG S n Λ) (RetainedUnit.IdxO hG S n ((fun z => P.applyT z + S.ef t) '' Λ)) ℂ,
      RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
          (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)) * Rinv = 1 ∧
        Rinv * RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
          (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)) = 1) ∧
    (RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
        (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n))).transpose *
      RetainedUnit.GamV hG S n ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
        (RetainedUnit.Vq (hS S) S.mT S.k (P.config t W) n) ((fun z => P.applyT z + S.ef t) '' Λ) *
      RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
        (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)) =
      RetainedUnit.GamV hG S n ΩD W Jf (RetainedUnit.Vq (hS S) S.mT S.k W n) Λ ∧
    (RetainedUnit.GamV hG S n ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
        (RetainedUnit.Vq (hS S) S.mT S.k (P.config t W) n) ((fun z => P.applyT z + S.ef t) '' Λ))⁻¹ =
      RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
          (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n)) *
        (RetainedUnit.GamV hG S n ΩD W Jf (RetainedUnit.Vq (hS S) S.mT S.k W n) Λ)⁻¹ *
        (RetainedUnit.coordMat hG S n Λ ((fun z => P.applyT z + S.ef t) '' Λ)
          (RetainedUnit.isoForm P (levelTrans S n t) (RetainedUnit.Vq (hS S) S.mT S.k W n))).transpose := by
  have hΓ'eq := RetainedUnit.GamV_agree hG hA ΩD (P.config t W) (RetainedUnit.isoForm P t W Jf)
    ((fun z => P.applyT z + S.ef t) '' Λ)
  have hK := P.GamV_config hG S n hn ht hΩ hd ΩD hΩD W hM hs hB hW Jf hl hg hV Λ
  obtain ⟨h1, h2⟩ := P.coordMat_iso_inv hG S hn t ht hΩ _ hV Λ
  rw [hΓ'eq]
  exact ⟨⟨_, h1, h2⟩, hK, RetainedUnit.inv_of_conjT_eq _ _ h1 h2 _ _ hK⟩

end Kernel

end SignedPerm
end RetainedSmallField

end CoreLean

end
