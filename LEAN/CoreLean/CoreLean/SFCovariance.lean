/-
`thm:propagators`(iii) for the operators of a sequence, the covariance under gauge transformations, with
`inN = True` and `log = Log` (the case of `thm:small-field`, `𝖺 = 1`):

* `ofs_up_single`, `Mcfg_gauge`, `ups`, `Mpow_gauge`: the averaged configurations transform with the restriction of
  the gauge transformation (`lem:average`(iii), `avgLogU_gauge`).
-/
module

public import CoreLean.SFL2DualG

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFCov

open MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `L(y + e_κ) = Ly + Le_κ` on the lattice `T^{(j)}`, `j < k`. -/
lemma ofs_up_single (h m k j : ℕ) (hj : j < k) (y : Site (nn h m k (j + 1))) (κ : Fin 4) :
    ofs (up h m k j y) (Pi.single κ ((2 * h + 1 : ℕ) : ℤ)) = up h m k j (y + unit _ κ) := by
  have key : ∀ b : ℕ, (((2 * h + 1) * ((b : ZMod (nn h m k (j + 1)))).val : ℕ) : ZMod (nn h m k j)) =
      (((2 * h + 1) * b : ℕ) : ZMod (nn h m k j)) := by
    intro b
    rw [ZMod.natCast_eq_natCast_iff', nn_succ h m k j hj, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
      ZMod.val_natCast, Nat.mod_mod]
  funext ν
  simp only [ofs, up, Pi.add_apply, unit]
  by_cases hν : ν = κ
  · subst hν
    simp only [Pi.single_eq_same]
    have e : y ν + 1 = (((y ν).val + 1 : ℕ) : ZMod (nn h m k (j + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [e, key]
    push_cast; ring
  · simp [Pi.single_apply, hν]

/-- **The covariance of the averaged configuration** (`lem:average`(iii)): `M(V^u) = M(V)^{u∘L}` on `T^{(j+1)}`. -/
theorem Mcfg_gauge (h m k j : ℕ) (hj : j < k) (V : Config N (nn h m k j)) (u : Site (nn h m k j) → GLN) :
    Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j (V.gauge u) =
      (Mcfg h m k (fun _ => True) (fun W => LogM (W : Mat)) j V).gauge (u ∘ up h m k j) := by
  funext κ y
  simp only [Mcfg, Config.gauge, Function.comp]
  have e : ∀ W : Config N (nn h m k j),
      avgG (fun _ => True) (fun W => LogM (W : Mat)) W (up h m k j y) κ h (2 * h + 1) =
        avgLogU W (up h m k j y) κ (2 * h + 1) (offP h) (ordG h) := fun W => by
    rw [avgLogU_eq_avgLogZ, avgLogZ_eq_avgZ]
    simp only [avgG]
    push_cast; rfl
  rw [e, e, avgLogU_gauge V u (up h m k j y) κ (2 * h + 1) (offP h) (ordG h) (fun x Γ => ordG_perm h x Γ),
    ofs_up_single h m k j hj y κ]

/-- The site of `T^{(0)}` of a site of `T^{(j)}`, `y ↦ L^jy`. -/
def ups (h m k : ℕ) : (j : ℕ) → Site (nn h m k j) → Site (nn h m k 0)
  | 0 => id
  | j + 1 => fun y => ups h m k j (up h m k j y)

/-- **The covariance of the averaged configurations** `M^j(U^u) = M^j(U)^{u∘L^j}` for `j ≤ k`. -/
theorem Mpow_gauge (h m k : ℕ) (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN) :
    ∀ j, j ≤ k → Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j =
      (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j).gauge (u ∘ ups h m k j)
  | 0, _ => rfl
  | j + 1, hj => by
      rw [Mpow, Mpow, Mpow_gauge h m k U u j (by omega), Mcfg_gauge h m k j (by omega)]
      rfl


/-- **The covariance of one block average** (`blockAvg_gauge`): `Q'(V^u)Ad_uλ = Ad_{u∘L}Q'(V)λ` on `T^{(j+1)}`. -/
theorem QpStep_gauge (h m k j : ℕ) (V : Config N (nn h m k j)) (u : Site (nn h m k j) → GLN)
    (lam : Form0 N (nn h m k j)) (hu : ∀ y : Site (nn h m k (j + 1)), ∀ X : Mat, ‖Ad (u (up h m k j y)) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ (y : Site (nn h m k (j + 1))) x i, ‖expsG V (up h m k j y) h x i‖ ≤ 1 / 1024) :
    SequenceOperators.QpStep h m k j (V.gauge u) (fun z => Ad (u z) (lam z)) =
      fun y => Ad (u (up h m k j y)) (SequenceOperators.QpStep h m k j V lam y) := by
  funext y
  rw [SequenceOperators.QpStep_apply, SequenceOperators.QpStep_apply]
  exact blockAvg_gauge V u lam (up h m k j y) h (hu y) (hY y)

/-- **The covariance of the composed averages** `Q'_j(U^u)Ad_uλ = Ad_{u∘L^j}Q'_j(U)λ` for `j ≤ k`, when the
gauge transformation is bounded on `Ad` and the exponents of the transports of the averaged configurations are small. -/
theorem Qpcomp_gauge (h m k : ℕ) (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < k → ∀ (y : Site (nn h m k (j + 1))) x i,
      ‖expsG (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) h x i‖ ≤ 1 / 1024)
    (lam : Form0 N (nn h m k 0)) :
    ∀ j, j ≤ k → SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j
        (fun z => Ad (u z) (lam z)) =
      fun y => Ad (u (ups h m k j y)) (SequenceOperators.Qpcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j
        lam y)
  | 0, _ => rfl
  | j + 1, hj => by
      rw [SequenceOperators.Qpcomp_succ, SequenceOperators.Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
        Qpcomp_gauge h m k U u hu hY lam j (by omega), Mpow_gauge h m k U u j (by omega)]
      exact QpStep_gauge h m k j _ (u ∘ ups h m k j) _ (fun y X => hu _ X) (hY j (by omega))


/-- `tr(Ad_gA Ad_gB) = tr(AB)`. -/
lemma ntr_Ad_Ad (g : GLN) (A B : Mat) : ntr (Ad g A * Ad g B) = ntr (A * B) := by
  rw [ntr_Ad_mul, Ad_inv_Ad]

/-- The weighted pairing is invariant under a pointwise conjugation. -/
lemma wpair_Ad {ι : Type*} [Fintype ι] (w : ι → ℂ) (v : ι → GLN) (f g : ι → Mat) :
    ConcretePairing.wpair w (fun i => Ad (v i) (f i)) (fun i => Ad (v i) (g i)) = ConcretePairing.wpair w f g := by
  simp only [ConcretePairing.wpair_apply, ntr_Ad_Ad]

/-- **The covariance of a compressed inverse**: if `A` is invertible, commutes with the compression `P`, and
`T'A = AT`, then `cinv(P, T')A = A cinv(P, T)`. -/
theorem cinv_conj {V : Type*} [AddCommGroup V] [Module ℂ V] (P T T' A Ai : Module.End ℂ V)
    (hA1 : A * Ai = 1) (hA2 : Ai * A = 1) (hPA : P * A = A * P) (hT : T' * A = A * T) (x : V) :
    CompressedInverse.cinv P T' (A x) = A (CompressedInverse.cinv P T x) := by
  set Au : (Module.End ℂ V)ˣ := ⟨A, Ai, hA1, hA2⟩
  have hK : CompressedInverse.ckern P T' = (Au : Module.End ℂ V) * CompressedInverse.ckern P T * Ai := by
    have hT' : T' = A * T * Ai := by
      calc T' = T' * (A * Ai) := by rw [hA1, mul_one]
        _ = A * T * Ai := by rw [← mul_assoc, hT]
    have hP' : P = A * P * Ai := by
      calc P = P * (A * Ai) := by rw [hA1, mul_one]
        _ = A * P * Ai := by rw [← mul_assoc, hPA]
    refine LinearMap.ext fun z => ?_
    have e1 : ∀ w, P w = A (P (Ai w)) := fun w => by
      have := congrArg (fun F : Module.End ℂ V => F w) hP'; simpa only [Module.End.mul_apply, Module.End.one_apply] using this
    have e2 : ∀ w, T' w = A (T (Ai w)) := fun w => by
      have := congrArg (fun F : Module.End ℂ V => F w) hT'; simpa only [Module.End.mul_apply, Module.End.one_apply] using this
    have e3 : ∀ w, Ai (A w) = w := fun w => by
      have := congrArg (fun F : Module.End ℂ V => F w) hA2; simpa only [Module.End.mul_apply, Module.End.one_apply] using this
    have e4 : ∀ w, A (Ai w) = w := fun w => by
      have := congrArg (fun F : Module.End ℂ V => F w) hA1; simpa only [Module.End.mul_apply, Module.End.one_apply] using this
    simp only [CompressedInverse.ckern_apply, Module.End.mul_apply, Au, Units.val_mk]
    rw [e1 (T' (P z)), e2 (P z), e1 z, e3, e3, map_add, map_sub, e4]
  have hKinv : Ring.inverse (CompressedInverse.ckern P T') =
      (Au : Module.End ℂ V) * Ring.inverse (CompressedInverse.ckern P T) * Ai := by
    have hAi : (Ai : Module.End ℂ V) = ((Au⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) := rfl
    rw [hK, hAi]
    by_cases hu : IsUnit (CompressedInverse.ckern P T)
    · obtain ⟨k, hk⟩ := hu
      rw [← hk, ← Units.val_mul, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit]
      simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
    · have hu' : ¬ IsUnit ((Au : Module.End ℂ V) * CompressedInverse.ckern P T * ((Au⁻¹ : (Module.End ℂ V)ˣ) :
          Module.End ℂ V)) := by
        intro h
        apply hu
        have : CompressedInverse.ckern P T = ((Au⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) *
            ((Au : Module.End ℂ V) * CompressedInverse.ckern P T * ((Au⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V)) *
              (Au : Module.End ℂ V) := by
          simp only [← mul_assoc, Units.inv_mul, one_mul]
          rw [mul_assoc, Units.inv_mul, mul_one]
        rw [this]
        exact ((Units.isUnit _).mul h).mul (Units.isUnit _)
      rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', mul_zero, zero_mul]
  have e1 : ∀ w, P (A w) = A (P w) := fun w => by
    have := congrArg (fun F : Module.End ℂ V => F w) hPA; simpa only [Module.End.mul_apply, Module.End.one_apply] using this
  have e3 : ∀ w, Ai (A w) = w := fun w => by
    have := congrArg (fun F : Module.End ℂ V => F w) hA2; simpa only [Module.End.mul_apply, Module.End.one_apply] using this
  simp only [CompressedInverse.cinv_apply, hKinv, Module.End.mul_apply, Au, Units.val_mk, e3, e1]

/-- **The compressed inverse of a product `Q G Q^*` is conjugated** with its factors: if
`Q' A = B Q`, `G' A = A G`, `Q'^* B = A Q^*` and `B` is invertible and commutes with `P`, then
`(Q' G' Q'^*)^{-1} B = B (Q G Q^*)^{-1}` for the inverses compressed by `P` (`cinv_conj`). -/
theorem cinv_comp_conj {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {P : Module.End ℂ W} {G G' : Module.End ℂ V} {Q Q' : V →ₗ[ℂ] W} {Qs Qs' : W →ₗ[ℂ] V}
    (A : Module.End ℂ V) (B Bi : Module.End ℂ W) (hB1 : B * Bi = 1) (hB2 : Bi * B = 1)
    (hPB : P * B = B * P) (hG : ∀ x, G' (A x) = A (G x)) (hQ : ∀ x, Q' (A x) = B (Q x))
    (hQs : ∀ y, Qs' (B y) = A (Qs y)) (y : W) :
    CompressedInverse.cinv P (Q' ∘ₗ G' ∘ₗ Qs') (B y) =
      B (CompressedInverse.cinv P (Q ∘ₗ G ∘ₗ Qs) y) :=
  cinv_conj P _ _ B Bi hB1 hB2 hPB (LinearMap.ext fun z => by
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, hQs, hG, hQ]) y

/-- **`H = G Q^*(Q G Q^*)^{-1}` is conjugated** with its factors, under the hypotheses of
`cinv_comp_conj`: `H' B = A H`. -/
theorem Hop_conj {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {P : Module.End ℂ W} {G G' : Module.End ℂ V} {Q Q' : V →ₗ[ℂ] W} {Qs Qs' : W →ₗ[ℂ] V}
    (A : Module.End ℂ V) (B Bi : Module.End ℂ W) (hB1 : B * Bi = 1) (hB2 : Bi * B = 1)
    (hPB : P * B = B * P) (hG : ∀ x, G' (A x) = A (G x)) (hQ : ∀ x, Q' (A x) = B (Q x))
    (hQs : ∀ y, Qs' (B y) = A (Qs y)) (y : W) :
    CompressedInverse.Hop P G' Q' Qs' (B y) = A (CompressedInverse.Hop P G Q Qs y) := by
  simp only [CompressedInverse.Hop, LinearMap.comp_apply]
  rw [cinv_comp_conj A B Bi hB1 hB2 hPB hG hQ hQs, hQs, hG]

/-- `Ad_v` pointwise, `μ ↦ (i ↦ Ad_{v(i)} μ(i))`, as a linear map of the functions on a type: the
action of the values of a gauge transformation on the functions on the points of `𝐁`
(`AdLB`) or on the bonds of the layers. -/
def AdLFun {ι : Type*} (v : ι → GLN) : Module.End ℂ (ι → Mat) where
  toFun μ i := Ad (v i) (μ i)
  map_add' μ ν := by funext i; simp only [Pi.add_apply, Ad_add]
  map_smul' c μ := by funext i; simp only [Pi.smul_apply, Ad_smul, RingHom.id_apply]

@[simp]
lemma AdLFun_apply {ι : Type*} (v : ι → GLN) (μ : ι → Mat) (i : ι) :
    AdLFun v μ i = Ad (v i) (μ i) :=
  rfl

lemma AdLFun_mul_inv {ι : Type*} (v : ι → GLN) : AdLFun v * AdLFun (fun i => (v i)⁻¹) = 1 := by
  refine LinearMap.ext fun μ => funext fun i => ?_
  simp only [mul_apply_eq_comp, AdLFun_apply, one_apply_eq_self]
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

lemma AdLFun_inv_mul {ι : Type*} (v : ι → GLN) : AdLFun (fun i => (v i)⁻¹) * AdLFun v = 1 := by
  refine LinearMap.ext fun μ => funext fun i => ?_
  simp only [mul_apply_eq_comp, AdLFun_apply, one_apply_eq_self, Ad_inv_Ad]

/-- The compression `π` of the functions commutes with `Ad_v` for `v` with values in the
stabiliser of `𝔤^c`. -/
lemma piFun_AdLFun [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {ι : Type*} {v : ι → GLN}
    (hv : ∀ i, v i ∈ G.lieCStabilizer) :
    SequenceOperators.piFun hG ι * AdLFun v = AdLFun v * SequenceOperators.piFun hG ι := by
  refine LinearMap.ext fun μ => funext fun i => ?_
  simp only [mul_apply_eq_comp, AdLFun_apply, SequenceOperators.piFun, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact proj_Ad_of_mem_lieCStabilizer hG (hv i) _

/-- The multiplication by a scalar weight commutes with `Ad_v`. -/
lemma mulW_AdLFun {ι : Type*} (w : ι → ℂ) (v : ι → GLN) :
    ConcretePairing.mulW w * AdLFun v = AdLFun v * ConcretePairing.mulW w := by
  refine LinearMap.ext fun μ => funext fun i => ?_
  simp only [mul_apply_eq_comp, AdLFun_apply, ConcretePairing.mulW, LinearMap.coe_mk,
    AddHom.coe_mk, Ad_smul]

variable (S : Lattices.SeqDom)

/-- The gauge transformation at the points of `𝐁`: `u_𝐁(y) = u(L^{j(y)}y)`. -/
def uB (u : Site (SequenceAverages.N0 S) → GLN) (y : SequenceIndex.BPt S) : GLN :=
  u (ups (SequenceAverages.hS S) S.mT S.k y.1.1 (SequenceAverages.crd S y.1.1 y.1.2))

/-- **The covariance of `Q'`**: `Q'(U^u)Ad_uλ = Ad_{u_𝐁}Q'(U)λ`. -/
theorem Qpseq_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024)
    (lam : Form0 N (SequenceAverages.N0 S)) (y : SequenceIndex.BPt S) :
    SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U lam y) := by
  rw [SequenceOperators.Qpseq_apply, SequenceOperators.Qpseq_apply,
    Qpcomp_gauge (SequenceAverages.hS S) S.mT S.k U u hu hY lam y.1.1 y.2.1]
  rfl

/-! ### The operators are covariant where the averages are

The covariance of the operators built on `Q'` and `Q` follows from that of `Q'` and `Q` alone, for any domain
`inN` and logarithm `log` of the averages: the statements `*_gauge_of` take the covariance of `Q'` (and of `Q`) as
hypotheses, and those for `inN = True`, `log = LogM` under the smallness of the exponents of the transports
(`*_gauge` here, `*_gauge_loc` in `SFCovarianceLoc.lean` and `SFCovarianceLoc1.lean`) are their cases. -/

/-- **The covariance of `Q'^*` from that of `Q'`**: if `Q'(U^u)Ad_uλ = Ad_{u_𝐁}Q'(U)λ` for every `λ`, then
`Q'^*(U^u)Ad_{u_𝐁}μ = Ad_uQ'^*(U)μ`, by the invariance of the pairings and the characterisation of the
transpose. -/
theorem QpseqStar_gauge_of {inN : GLN → Prop} {log : GLN → Mat} {U : Config N (SequenceAverages.N0 S)}
    {u : Site (SequenceAverages.N0 S) → GLN}
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (μ : SequenceIndex.BPt S → Mat) :
    SequenceOperators.QpseqStar S inN log (U.gauge u) (fun y => Ad (uB S u y) (μ y)) =
      fun x => Ad (u x) (SequenceOperators.QpseqStar S inN log U μ x) := by
  have hnd := SequenceOperators.pairForm0_nondegenerate (N := N) (n := SequenceAverages.N0 S)
    (SequenceAverages.a0_pos S)
  rw [← sub_eq_zero]
  refine hnd.1 _ fun lam => ?_
  set lam0 : Form0 N (SequenceAverages.N0 S) := fun x => Ad (u x)⁻¹ (lam x)
  have hlam : lam = fun x => Ad (u x) (lam0 x) := by
    funext x; simp only [lam0]; rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SequenceOperators.QpseqStar_spec, hlam, funext (hQp lam0)]
  simp only [SequenceIndex.pairB, CriticalConcrete.pairF]
  rw [wpair_Ad, ← CriticalConcrete.pairF, ← SequenceIndex.pairB, ← SequenceOperators.QpseqStar_spec]
  simp only [SequenceOperators.pairForm0]
  rw [wpair_Ad]

/-- **The covariance of `Q'^*`**: `Q'^*(U^u)Ad_{u_𝐁}μ = Ad_uQ'^*(U)μ`, by the invariance of the pairings and the
characterisation of the transpose. -/
theorem QpseqStar_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024)
    (μ : SequenceIndex.BPt S → Mat) :
    SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
        (fun y => Ad (uB S u y) (μ y)) =
      fun x => Ad (u x) (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U μ x) :=
  QpseqStar_gauge_of S (Qpseq_gauge S U u hu hY) μ

/-- `Ad_u` as a linear map of the `0`-forms. -/
def AdL0 (u : Site (SequenceAverages.N0 S) → GLN) : Module.End ℂ (Form0 N (SequenceAverages.N0 S)) where
  toFun := AdF0 u
  map_add' l l' := by funext x; simp only [AdF0, Pi.add_apply, Ad_add]
  map_smul' c l := by funext x; simp only [AdF0, Pi.smul_apply, Ad_smul, RingHom.id_apply]

lemma AdL0_apply (u : Site (SequenceAverages.N0 S) → GLN) (l : Form0 N (SequenceAverages.N0 S)) :
    AdL0 S u l = fun x => Ad (u x) (l x) := rfl

lemma AdL0_mul_inv (u : Site (SequenceAverages.N0 S) → GLN) : AdL0 S u * AdL0 S (fun x => (u x)⁻¹) = 1 := by
  refine LinearMap.ext fun l => ?_
  funext x
  simp only [mul_apply_eq_comp, AdL0_apply, one_apply_eq_self]
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

lemma AdL0_inv_mul (u : Site (SequenceAverages.N0 S) → GLN) : AdL0 S (fun x => (u x)⁻¹) * AdL0 S u = 1 := by
  refine LinearMap.ext fun l => ?_
  funext x
  simp only [mul_apply_eq_comp, AdL0_apply, one_apply_eq_self]
  rw [Ad_inv_Ad]

/-- `Ad_u` on the `0`-forms is the pointwise action of the values of `u`. -/
lemma AdL0_eq_AdLFun (u : Site (SequenceAverages.N0 S) → GLN) : AdL0 S u = AdLFun u := rfl

/-- **The covariance of the constraint operator** `Q'^*𝖺Q'` from that of `Q'`. -/
theorem constraintOp0_gauge_of {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (aa : ℝ) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.constraintOp0 S inN log (U.gauge u) aa (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.constraintOp0 S inN log U aa lam x) := by
  simp only [SequenceOperators.constraintOp0, LinearMap.comp_apply]
  rw [funext (hQp lam)]
  have hW : ∀ (w : SequenceIndex.BPt S → ℂ) (q : SequenceIndex.BPt S → Mat),
      ConcretePairing.mulW w (fun y => Ad (uB S u y) (q y)) = fun y => Ad (uB S u y) (ConcretePairing.mulW w q y) :=
    fun w q => by funext y; simp only [ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk, Ad_smul]
  rw [hW, QpseqStar_gauge_of S hQp]

/-- **The covariance of the constraint operator** `Q'^*𝖺Q'`. -/
theorem constraintOp0_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024)
    (aa : ℝ) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa
        (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) U aa lam x) :=
  constraintOp0_gauge_of S (Qpseq_gauge S U u hu hY) aa lam

/-- **The covariance of `Δ'_𝖺 = Δ_U + Q'^*𝖺Q'`** from that of `Q'`. -/
theorem DeltaP_gauge_of {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (aa : ℝ) :
    SequenceOperators.DeltaP S inN log (U.gauge u) aa * AdL0 S u =
      AdL0 S u * SequenceOperators.DeltaP S inN log U aa := by
  refine LinearMap.ext fun lam => ?_
  simp only [mul_apply_eq_comp, SequenceOperators.DeltaP, LinearMap.add_apply, LinearMap.comp_apply, AdL0_apply]
  rw [constraintOp0_gauge_of S hQp aa lam, SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply,
    SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply]
  have h1 := D0_gauge (((SequenceAverages.a0 S : ℝ) : ℂ)) U u lam
  have h2 := Ds1_gauge (((SequenceAverages.a0 S : ℝ) : ℂ)) U u (D0 (((SequenceAverages.a0 S : ℝ) : ℂ)) U lam)
  rw [show (fun z => Ad (u z) (lam z)) = AdF0 u lam from rfl, h1, h2]
  funext x
  simp only [AdF0, Pi.add_apply, Ad_add]

/-- **The covariance of `Δ'_𝖺 = Δ_U + Q'^*𝖺Q'`**. -/
theorem DeltaP_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024)
    (aa : ℝ) :
    SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa * AdL0 S u =
      AdL0 S u * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa :=
  DeltaP_gauge_of S (Qpseq_gauge S U u hu hY) aa

/-- The compression `Π₀` of the `0`-forms commutes with `Ad_u` for `u` with values in the stabiliser of `𝔤^c`. -/
lemma piF0_AdL0 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer) (ΩD : Set (Site (SequenceAverages.N0 S))) :
    SequenceOperators.piF0 hG ΩD * AdL0 S u = AdL0 S u * SequenceOperators.piF0 hG ΩD := by
  refine LinearMap.ext fun l => ?_
  funext x
  simp only [mul_apply_eq_comp, AdL0_apply, SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : x ∈ ΩD
  · simp only [Set.indicator_of_mem hx, proj_Ad_of_mem_lieCStabilizer hG (huG x)]
  · simp [Set.indicator_of_notMem hx, Ad]

/-- **`thm:propagators`(iii) for `G'` from the covariance of `Q'`**: for a gauge transformation `u` with values in
the stabiliser of `𝔤^c` (which contains `G` and `G^c`) at which `Q'` is covariant, `G'(U^u)Ad_u = Ad_uG'(U)`. -/
theorem Gp_gauge_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Gp S hG inN log (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Gp S hG inN log U aa ΩD lam x) :=
  cinv_conj (SequenceOperators.piF0 hG ΩD) _ _ (AdL0 S u) (AdL0 S (fun x => (u x)⁻¹)) (AdL0_mul_inv S u)
    (AdL0_inv_mul S u) (piF0_AdL0 S hG huG ΩD) (DeltaP_gauge_of S hQp aa) lam

/-- **`thm:propagators`(iii) for `G'`**: for a gauge transformation `u` with values in `G^c`, bounded on `Ad`, and
the exponents of the transports of the averaged configurations of `U` small, `G'(U^u)Ad_u = Ad_uG'(U)`. -/
theorem Gp_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024)
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) :=
  Gp_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge S U u hu hY) aa ΩD lam

/-- `Ad_{u_𝐁}` as a linear map of the functions on `𝐁`. -/
def AdLB (u : Site (SequenceAverages.N0 S) → GLN) : Module.End ℂ (SequenceIndex.BPt S → Mat) where
  toFun μ y := Ad (uB S u y) (μ y)
  map_add' μ ν := by funext y; simp only [Pi.add_apply, Ad_add]
  map_smul' c μ := by funext y; simp only [Pi.smul_apply, Ad_smul, RingHom.id_apply]

lemma AdLB_apply (u : Site (SequenceAverages.N0 S) → GLN) (μ : SequenceIndex.BPt S → Mat) :
    AdLB S u μ = fun y => Ad (uB S u y) (μ y) := rfl

/-- `Ad_{u_𝐁}` is the pointwise action of the values of `u` at the points of `𝐁`. -/
lemma AdLB_eq_AdLFun (u : Site (SequenceAverages.N0 S) → GLN) : AdLB S u = AdLFun (uB S u) := rfl

/-- `u_𝐁⁻¹ = (u⁻¹)_𝐁`. -/
lemma uB_inv (u : Site (SequenceAverages.N0 S) → GLN) (y : SequenceIndex.BPt S) :
    uB S (fun x => (u x)⁻¹) y = (uB S u y)⁻¹ := rfl

lemma AdLB_mul_inv (u : Site (SequenceAverages.N0 S) → GLN) : AdLB S u * AdLB S (fun x => (u x)⁻¹) = 1 := by
  refine LinearMap.ext fun (μ : SequenceIndex.BPt S → Mat) => ?_
  funext y
  simp only [Module.End.mul_apply, AdLB_apply, Module.End.one_apply, uB_inv]
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

lemma AdLB_inv_mul (u : Site (SequenceAverages.N0 S) → GLN) : AdLB S (fun x => (u x)⁻¹) * AdLB S u = 1 := by
  refine LinearMap.ext fun (μ : SequenceIndex.BPt S → Mat) => ?_
  funext y
  simp only [Module.End.mul_apply, AdLB_apply, Module.End.one_apply, uB_inv]
  rw [Ad_inv_Ad]

/-- **The covariance of `Q'G'²Q'^*`** from that of `Q'`. -/
theorem Mop_gauge_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) :
    CompressedInverse.Mop (SequenceOperators.Gp S hG inN log (U.gauge u) aa ΩD)
        (SequenceOperators.Qpseq S inN log (U.gauge u)) (SequenceOperators.QpseqStar S inN log (U.gauge u)) * AdLB S u =
      AdLB S u * CompressedInverse.Mop (SequenceOperators.Gp S hG inN log U aa ΩD)
        (SequenceOperators.Qpseq S inN log U) (SequenceOperators.QpseqStar S inN log U) := by
  refine LinearMap.ext fun μ => ?_
  simp only [Module.End.mul_apply, CompressedInverse.Mop, LinearMap.comp_apply, AdLB_apply]
  rw [QpseqStar_gauge_of S hQp, Gp_gauge_of S hG huG hQp, Gp_gauge_of S hG huG hQp]
  exact funext (hQp _)

/-- **The covariance of `Q'G'²Q'^*`**. -/
theorem Mop_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024)
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) :
    CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)) * AdLB S u =
      AdLB S u * CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U) :=
  Mop_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge S U u hu hY) aa ΩD

/-- `π_𝐁` commutes with `Ad_{u_𝐁}` for `u` with values in the stabiliser of `𝔤^c`. -/
lemma piFun_AdLB_of_mem_lieCStabilizer [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {u : Site (SequenceAverages.N0 S) → GLN} (huG : ∀ x, u x ∈ G.lieCStabilizer) :
    SequenceOperators.piFun hG (SequenceIndex.BPt S) * AdLB S u =
      AdLB S u * SequenceOperators.piFun hG (SequenceIndex.BPt S) :=
  AdLB_eq_AdLFun S u ▸ piFun_AdLFun hG fun _ => huG _

/-- `π_𝐁` commutes with `Ad_{u_𝐁}` for `u` in `G^c`. -/
lemma piFun_AdLB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (u : Site (SequenceAverages.N0 S) → GLN)
    (huG : ∀ x, u x ∈ G.complexified) : SequenceOperators.piFun hG (SequenceIndex.BPt S) * AdLB S u =
    AdLB S u * SequenceOperators.piFun hG (SequenceIndex.BPt S) :=
  piFun_AdLB_of_mem_lieCStabilizer S hG fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x)

/-- **`thm:propagators`(iii), the block inverse, from the covariance of `Q'`**: the kernel of `(Q'G'²Q'^*)^{-1}` is
conjugated by the values of `u` at the points of `𝐁`. -/
theorem blockInv_gauge_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (μ : SequenceIndex.BPt S → Mat) :
    CompressedInverse.cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S))
      (CompressedInverse.Mop (SequenceOperators.Gp S hG inN log (U.gauge u) aa ΩD)
        (SequenceOperators.Qpseq S inN log (U.gauge u)) (SequenceOperators.QpseqStar S inN log (U.gauge u)))
        (fun y => Ad (uB S u y) (μ y)) =
      fun y => Ad (uB S u y) (CompressedInverse.cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S))
        (CompressedInverse.Mop (SequenceOperators.Gp S hG inN log U aa ΩD)
        (SequenceOperators.Qpseq S inN log U) (SequenceOperators.QpseqStar S inN log U)) μ y) :=
  cinv_conj (SequenceOperators.piFun hG (SequenceIndex.BPt S)) _ _ (AdLB S u) (AdLB S (fun x => (u x)⁻¹))
    (AdLB_mul_inv S u) (AdLB_inv_mul S u) (piFun_AdLB_of_mem_lieCStabilizer S hG huG)
    (Mop_gauge_of S hG huG hQp aa ΩD) μ

/-- **`thm:propagators`(iii), the block inverse**: the kernel of `(Q'G'²Q'^*)^{-1}` is conjugated by the values of `u`
at the points of `𝐁`. -/
theorem blockInv_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024)
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (μ : SequenceIndex.BPt S → Mat) :
    CompressedInverse.cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S))
        (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)))
        (fun y => Ad (uB S u y) (μ y)) =
      fun y => Ad (uB S u y) (CompressedInverse.cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S))
        (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U)) μ y) :=
  blockInv_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge S U u hu hY)
    aa ΩD μ

/-- **`thm:propagators`(iii) for `P`, from the covariance of `Q'`**: `P(U^u)Ad_u = Ad_uP(U)`. -/
theorem Ps_gauge_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Ps S hG inN log (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Ps S hG inN log U aa ΩD lam x) := by
  simp only [SequenceOperators.Ps, CompressedInverse.Xop_apply]
  rw [Gp_gauge_of S hG huG hQp, funext (hQp _), blockInv_gauge_of S hG huG hQp aa ΩD, QpseqStar_gauge_of S hQp,
    Gp_gauge_of S hG huG hQp]

/-- **`thm:propagators`(iii) for `P`**: `P(U^u)Ad_u = Ad_uP(U)`. -/
theorem Ps_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024)
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) :=
  Ps_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge S U u hu hY) aa ΩD lam

/-- **`thm:propagators`(iii) for `R = Π₀ - P`, from the covariance of `Q'`**. -/
theorem Rs_gauge_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Rs S hG inN log (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Rs S hG inN log U aa ΩD lam x) := by
  simp only [SequenceOperators.Rs, CompressedInverse.Rop, LinearMap.sub_apply]
  have hP := Ps_gauge_of S hG huG hQp aa ΩD lam
  simp only [SequenceOperators.Ps] at hP
  rw [hP]
  have hpi := congrArg (fun T : Module.End ℂ (Form0 N (SequenceAverages.N0 S)) => T lam) (piF0_AdL0 S hG huG ΩD)
  simp only [Module.End.mul_apply, AdL0_apply] at hpi
  rw [hpi]
  funext x
  simp only [Pi.sub_apply, Ad_sub]

/-- **`thm:propagators`(iii) for `R = Π₀ - P`**. -/
theorem Rs_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024)
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (lam : Form0 N (SequenceAverages.N0 S)) :
    SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD (fun z => Ad (u z) (lam z)) =
      fun x => Ad (u x) (SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD lam x) :=
  Rs_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge S U u hu hY) aa ΩD lam

section HessGauge

variable {n : ℕ} [NeZero n] (a : ℂ)

/-- `Ad_g(XY) = Ad_gX Ad_gY`. -/
lemma Ad_mul_mat (g : GLN) (X Y : Mat) : Ad g (X * Y) = Ad g X * Ad g Y := by
  simp only [Ad, Matrix.mul_assoc, Units.inv_mul_cancel_left]

/-- `tr Ad_gX = tr X`. -/
lemma ntr_Ad_self (g : GLN) (X : Mat) : ntr (Ad g X) = ntr X := by
  unfold ntr; rw [show Ad g X = (g : Mat) * X * ((g⁻¹ : GLN) : Mat) from rfl, trace_conj]

lemma Ad_one_mat (g : GLN) : Ad g (1 : Mat) = 1 := by
  simp only [Ad, Matrix.mul_one, Units.mul_inv]

lemma brk_Ad (g : GLN) (X Y : Mat) : brk (Ad g X) (Ad g Y) = Ad g (brk X Y) := by
  simp only [brk, Ad_mul_mat, Ad_sub]

lemma commPBil_Ad (g : GLN) (B B' : Fin 4 → Mat) :
    commPBil (fun i => Ad g (B i)) (fun i => Ad g (B' i)) = Ad g (commPBil B B') := by
  simp only [commPBil, plaqPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, brk_Ad, ← Ad_add,
    Ad_smul, add_zero]

/-- The four transported edge values of a plaquette are conjugated by `u(x)`. -/
lemma pexp_gauge (A : Form1 N n) (U : Config N n) (u : Site n → GLN) (μ ν : Fin 4) (x : Site n) :
    pexp (AdF1 u A) (U.gauge u) μ ν x = fun i => Ad (u x) (pexp A U μ ν x i) := by
  have hneg : ∀ (g : GLN) (X : Mat), Ad g (-X) = -Ad g X := fun g X => by simpa using Ad_smul g (-1) X
  funext i
  fin_cases i
  · rfl
  · show Ad ((U.gauge u) μ x) (Ad (u (x + unit n μ)) (A ν (x + unit n μ))) = Ad (u x) (Ad (U μ x) (A ν (x + unit n μ)))
    rw [show (U.gauge u) μ x = u x * U μ x * (u (x + unit n μ))⁻¹ from rfl, Ad_gauge]
  · show Ad ((U.gauge u) ν x) (-(Ad (u (x + unit n ν)) (A μ (x + unit n ν)))) =
      Ad (u x) (Ad (U ν x) (-A μ (x + unit n ν)))
    rw [show (U.gauge u) ν x = u x * U ν x * (u (x + unit n ν))⁻¹ from rfl, ← hneg, Ad_gauge]
  · show -(Ad (u x) (A ν x)) = Ad (u x) (-A ν x)
    rw [hneg]

/-- **The terms of the Hessian form are gauge invariant**. -/
lemma hessTermBil_gauge (A B : Form1 N n) (U : Config N n) (u : Site n → GLN) (μ ν : Fin 4) (x : Site n) :
    hessTermBil a (AdF1 u A) (AdF1 u B) (U.gauge u) μ ν x = hessTermBil a A B U μ ν x := by
  have hD : ∀ C : Form1 N n, D1 a (U.gauge u) (AdF1 u C) μ ν x = Ad (u x) (D1 a U C μ ν x) := fun C => by
    rw [D1_gauge]; rfl
  have hre : reW (plaq (U.gauge u) μ ν x) - 1 = Ad (u x) (reW (plaq U μ ν x) - 1) := by
    rw [plaq_gauge, reW_conj, Ad_sub, Ad_one_mat]; rfl
  have him : imW (plaq (U.gauge u) μ ν x) = Ad (u x) (imW (plaq U μ ν x)) := by
    rw [imW_plaq_gauge]; rfl
  unfold hessTermBil
  rw [hD, hD, hre, him, pexp_gauge, pexp_gauge, commPBil_Ad, ← Ad_mul_mat, ← Ad_mul_mat, ← Ad_add, ← Ad_smul,
    ← Ad_mul_mat, ntr_Ad_self, ← Ad_mul_mat, ntr_Ad_self]

/-- **The Hessian form is gauge invariant**: `β_{U^u}(Ad_uA, Ad_uB) = β_U(A, B)`. -/
lemma hessBil_gauge (A B : Form1 N n) (U : Config N n) (u : Site n → GLN) :
    hessBil a (AdF1 u A) (AdF1 u B) (U.gauge u) = hessBil a A B U := by
  unfold hessBil
  simp only [hessTermBil_gauge]

/-- `Ad_u` of a `1`-form concentrated at `(μ, x)`. -/
lemma AdF1_single1 (u : Site n → GLN) (μ : Fin 4) (x : Site n) (Z : Mat) :
    AdF1 u (single1 μ x Z) = single1 μ x (Ad (u x) Z) := by
  funext ν z
  simp only [AdF1, single1]
  by_cases hν : ν = μ
  · subst hν
    by_cases hz : z = x
    · subst hz; simp
    · simp [hz, show Ad (u z) (0 : Mat) = 0 by simpa using Ad_smul (u z) 0 (0 : Mat)]
  · simp [hν, show Ad (u z) (0 : Mat) = 0 by simpa using Ad_smul (u z) 0 (0 : Mat)]

/-- **The covariance of `Δ'(U)`** for `u` with values in the stabiliser of `𝔤^c` (which contains `G` and `G^c`). -/
lemma hessOp'_gauge_of_mem_lieCStabilizer [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ha : a ≠ 0)
    (A : Form1 N n) (U : Config N n) (u : Site n → GLN) (huG : ∀ x, u x ∈ G.lieCStabilizer) :
    hessOp' a hG (U.gauge u) (AdF1 u A) = AdF1 u (hessOp' a hG U A) := by
  funext μ x
  have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
  have h1 := hessOp'_mem a hG (U.gauge u) (AdF1 u A) μ x
  have h2 : Ad (u x) (hessOp' a hG U A μ x) ∈ G.lieC :=
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (huG x) (hessOp'_mem a hG U A μ x)
  have huinv : (u x)⁻¹ ∈ G.lieCStabilizer := Subgroup.inv_mem _ (huG x)
  have key : ∀ Z ∈ G.lieC, ntr (Z * hessOp' a hG (U.gauge u) (AdF1 u A) μ x) =
      ntr (Z * Ad (u x) (hessOp' a hG U A μ x)) := by
    intro Z hZ
    have hZ' : Ad (u x)⁻¹ Z ∈ G.lieC := GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer huinv hZ
    have e1 := hessOp'_spec a hG ha (U.gauge u) (AdF1 u A) μ x hZ
    have e2 := hessOp'_spec a hG ha U A μ x hZ'
    have hs : single1 μ x Z = AdF1 u (single1 μ x (Ad (u x)⁻¹ Z)) := by
      rw [AdF1_single1, ← Ad_mul, mul_inv_cancel, Ad_one]
    rw [hs, hessBil_gauge, ← e2] at e1
    have e3 : ntr (Ad (u x)⁻¹ Z * hessOp' a hG U A μ x) = ntr (Z * Ad (u x) (hessOp' a hG U A μ x)) := by
      rw [show Ad (u x)⁻¹ Z * hessOp' a hG U A μ x = Ad (u x)⁻¹ (Z * Ad (u x) (hessOp' a hG U A μ x)) by
        rw [Ad_mul_mat, Ad_inv_Ad], ntr_Ad_self]
    rw [← e3]
    exact mul_left_cancel₀ ha4 e1
  have hinj := trPairing_injective hG
  have : (⟨_, h1⟩ : GaugeGroup.lieCSubmodule hG) = ⟨_, h2⟩ := by
    apply hinj
    refine LinearMap.ext fun Z => ?_
    simp only [trPairing, LinearMap.coe_mk, AddHom.coe_mk]
    exact key Z Z.2
  have h3 := congrArg Subtype.val this
  simpa [AdF1] using h3

/-- **The covariance of `Δ'(U)`** for `u` with values in `G^c`. -/
lemma hessOp'_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ha : a ≠ 0) (A : Form1 N n) (U : Config N n)
    (u : Site n → GLN) (huG : ∀ x, u x ∈ G.complexified) :
    hessOp' a hG (U.gauge u) (AdF1 u A) = AdF1 u (hessOp' a hG U A) :=
  hessOp'_gauge_of_mem_lieCStabilizer a hG ha A U u fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x)

/-- **The covariance of `Δ(U) = D^*_UD_U + Δ'(U)`** on `1`-forms, for `u` with values in the
stabiliser of `𝔤^c`. -/
lemma hessOp_gauge_of_mem_lieCStabilizer [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ha : a ≠ 0)
    (A : Form1 N n) (U : Config N n) (u : Site n → GLN) (huG : ∀ x, u x ∈ G.lieCStabilizer) :
    hessOp a hG (U.gauge u) (AdF1 u A) = AdF1 u (hessOp a hG U A) := by
  unfold hessOp
  rw [D1_gauge, Ds2_gauge, hessOp'_gauge_of_mem_lieCStabilizer a hG ha A U u huG]
  funext μ x
  simp only [AdF1, Pi.add_apply, Ad_add]

/-- **The covariance of `Δ(U) = D^*_UD_U + Δ'(U)`** on `1`-forms, for `u` with values in `G^c`. -/
lemma hessOp_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ha : a ≠ 0) (A : Form1 N n) (U : Config N n)
    (u : Site n → GLN) (huG : ∀ x, u x ∈ G.complexified) :
    hessOp a hG (U.gauge u) (AdF1 u A) = AdF1 u (hessOp a hG U A) :=
  hessOp_gauge_of_mem_lieCStabilizer a hG ha A U u fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x)

end HessGauge



/-- **The covariance of one linear part of the relative average** (`Qlin_gauge`). -/
theorem Qstep_gauge (h m k j : ℕ) (hj : j < k) (V : Config N (nn h m k j)) (u : Site (nn h m k j) → GLN)
    (B : Form1 N (nn h m k j)) (hu : ∀ z (X : Mat), ‖Ad (u z) X‖ ≤ 2 * ‖X‖)
    (hg : ∀ y : Site (nn h m k (j + 1)), GoodAt V (up h m k j y) h)
    (hl : ∀ (y : Site (nn h m k (j + 1))) κ, LoopsGood V (up h m k j y) κ h) :
    MultiscaleAverages.Qstep h m k j (V.gauge u) (AdF1 u B) =
      AdF1 (u ∘ up h m k j) (MultiscaleAverages.Qstep h m k j V B) := by
  funext κ y
  simp only [MultiscaleAverages.Qstep_apply, AdF1, Function.comp]
  have hc : cPlus (up h m k j y) κ h = up h m k j (y + unit _ κ) := ofs_up_single h m k j hj y κ
  have hg' : GoodAt V (cPlus (up h m k j y) κ h) h := by rw [hc]; exact hg _
  exact Qlin_gauge u (hg y) hg' (hl y κ) (hu _) (hu _) B

/-- **The covariance of the composed linear parts** `Q_j(U^u)Ad_uA = Ad_{u∘L^j}Q_j(U)A` for `j ≤ k`. -/
theorem Qcomp_gauge (h m k : ℕ) (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hg : ∀ j, j < k → ∀ y : Site (nn h m k (j + 1)),
      GoodAt (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) h)
    (hl : ∀ j, j < k → ∀ (y : Site (nn h m k (j + 1))) κ,
      LoopsGood (Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j) (up h m k j y) κ h)
    (A : Form1 N (nn h m k 0)) :
    ∀ j, j ≤ k → MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) j (AdF1 u A) =
      AdF1 (u ∘ ups h m k j) (MultiscaleAverages.Qcomp h m k (fun _ => True) (fun W => LogM (W : Mat)) U j A)
  | 0, _ => rfl
  | j + 1, hj => by
      rw [MultiscaleAverages.Qcomp_succ, MultiscaleAverages.Qcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
        Qcomp_gauge h m k U u hu hg hl A j (by omega), Mpow_gauge h m k U u j (by omega)]
      exact Qstep_gauge h m k j (by omega) _ (u ∘ ups h m k j) _ (fun z X => hu _ X) (hg j (by omega))
        (hl j (by omega))

/-- The gauge transformation at the layer bonds: `u_c = u(L^{j(c)}c₋)`. -/
def uC (u : Site (SequenceAverages.N0 S) → GLN) (c : SequenceIndex.LBond S) : GLN :=
  u (ups (SequenceAverages.hS S) S.mT S.k c.1.1 (SequenceAverages.crd S c.1.1 c.1.2.1))

/-- **The covariance of `Q`** on `1`-forms. -/
theorem Qseq_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hg : ∀ j, j < S.k → ∀ y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1)),
      GoodAt (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S))
    (hl : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) κ,
      LoopsGood (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) κ (SequenceAverages.hS S))
    (A : Form1 N (SequenceAverages.N0 S)) (c : SequenceIndex.LBond S) :
    SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) c =
      Ad (uC S u c) (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c) := by
  rw [SequenceAverages.Qseq_apply, SequenceAverages.Qseq_apply,
    Qcomp_gauge (SequenceAverages.hS S) S.mT S.k U u hu hg hl A c.1.1 c.2.1]
  rfl

/-- **The covariance of `Q^*` from that of `Q`**: if `Q(U^u)Ad_uA = Ad_{u_c}Q(U)A` for every `A`, then
`Q^*(U^u)Ad_{u_c}μ = Ad_uQ^*(U)μ`, by the invariance of the pairings and the characterisation of the transpose. -/
theorem QseqStar_gauge_of {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hQ : ∀ A c, SequenceAverages.Qseq S inN log (U.gauge u) (AdF1 u A) c =
      Ad (uC S u c) (SequenceAverages.Qseq S inN log U A c))
    (μ : SequenceIndex.LBond S → Mat) :
    SequenceAverages.QseqStar S inN log (U.gauge u) (fun c => Ad (uC S u c) (μ c)) =
      AdF1 u (SequenceAverages.QseqStar S inN log U μ) := by
  have hnd := ConcretePairing.pairForm1_nondegenerate (N := N) (n := SequenceAverages.N0 S)
    (SequenceAverages.a0_pos S)
  rw [← sub_eq_zero]
  refine hnd.1 _ fun A => ?_
  set A0 : Form1 N (SequenceAverages.N0 S) := fun ν x => Ad (u x)⁻¹ (A ν x)
  have hA : A = AdF1 u A0 := by
    funext ν x; simp only [AdF1, A0]; rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SequenceAverages.QseqStar_spec, hA, funext (hQ A0)]
  simp only [SequenceIndex.pairLB, CriticalConcrete.pairF]
  rw [wpair_Ad, ← CriticalConcrete.pairF, ← SequenceIndex.pairLB, ← SequenceAverages.QseqStar_spec]
  simp only [ConcretePairing.pairForm1_apply']
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact (wpair_Ad _ (fun x => u x) _ _).symm

/-- **The covariance of `Q^*`** on `1`-forms. -/
theorem QseqStar_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hg : ∀ j, j < S.k → ∀ y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1)),
      GoodAt (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S))
    (hl : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) κ,
      LoopsGood (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) κ (SequenceAverages.hS S))
    (μ : SequenceIndex.LBond S → Mat) :
    SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
        (fun c => Ad (uC S u c) (μ c)) =
      AdF1 u (SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U μ) :=
  QseqStar_gauge_of S (Qseq_gauge S U u hu hg hl) μ

/-- `Ad_u` as a linear map of the `1`-forms. -/
def AdL1 (u : Site (SequenceAverages.N0 S) → GLN) : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) where
  toFun := AdF1 u
  map_add' A A' := by funext μ x; simp only [AdF1, Pi.add_apply, Ad_add]
  map_smul' c A := by funext μ x; simp only [AdF1, Pi.smul_apply, Ad_smul, RingHom.id_apply]

lemma AdL1_apply (u : Site (SequenceAverages.N0 S) → GLN) (A : Form1 N (SequenceAverages.N0 S)) :
    AdL1 S u A = AdF1 u A := rfl

lemma AdL1_mul_inv (u : Site (SequenceAverages.N0 S) → GLN) : AdL1 S u * AdL1 S (fun x => (u x)⁻¹) = 1 := by
  refine LinearMap.ext fun (A : Form1 N (SequenceAverages.N0 S)) => ?_
  funext μ x
  simp only [Module.End.mul_apply, AdL1_apply, AdF1, Module.End.one_apply]
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

lemma AdL1_inv_mul (u : Site (SequenceAverages.N0 S) → GLN) : AdL1 S (fun x => (u x)⁻¹) * AdL1 S u = 1 := by
  refine LinearMap.ext fun (A : Form1 N (SequenceAverages.N0 S)) => ?_
  funext μ x
  simp only [Module.End.mul_apply, AdL1_apply, AdF1, Module.End.one_apply]
  rw [Ad_inv_Ad]

/-- The smallness of the exponents of the transports from `GoodAt`. -/
lemma hY_of_good (U : Config N (SequenceAverages.N0 S))
    (hg : ∀ j, j < S.k → ∀ y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1)),
      GoodAt (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S)) :
    ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) x i,
      ‖expsG (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S) x i‖ ≤ 1 / 1024 :=
  fun j hj y x i => le_of_lt ((norm_le_pi_norm _ i).trans_lt ((hg j hj y).2 x))

/-- **The covariance of the constraint operator** `Q^*𝖺Q` on `1`-forms, from that of `Q`. -/
theorem constraintOp_gauge_of {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (hQ : ∀ A c, SequenceAverages.Qseq S inN log (U.gauge u) (AdF1 u A) c =
      Ad (uC S u c) (SequenceAverages.Qseq S inN log U A c))
    (aa : ℂ) (A : Form1 N (SequenceAverages.N0 S)) :
    SequenceAverages.constraintOp S inN log (U.gauge u) aa (AdF1 u A) =
      AdF1 u (SequenceAverages.constraintOp S inN log U aa A) := by
  simp only [SequenceAverages.constraintOp, LinearMap.comp_apply]
  rw [funext (hQ A)]
  have hW : ∀ (w : SequenceIndex.LBond S → ℂ) (q : SequenceIndex.LBond S → Mat),
      ConcretePairing.mulW w (fun c => Ad (uC S u c) (q c)) = fun c => Ad (uC S u c) (ConcretePairing.mulW w q c) :=
    fun w q => by funext c; simp only [ConcretePairing.mulW, LinearMap.coe_mk, AddHom.coe_mk, Ad_smul]
  rw [hW, QseqStar_gauge_of S hQ]

/-- **The covariance of the constraint operator** `Q^*𝖺Q` on `1`-forms. -/
theorem constraintOp_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hg : ∀ j, j < S.k → ∀ y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1)),
      GoodAt (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S))
    (hl : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) κ,
      LoopsGood (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) κ (SequenceAverages.hS S))
    (aa : ℂ) (A : Form1 N (SequenceAverages.N0 S)) :
    SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa (AdF1 u A) =
      AdF1 u (SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa A) :=
  constraintOp_gauge_of S (Qseq_gauge S U u hu hg hl) aa A

/-- **The covariance of `Δ_𝖺 = Δ(U) + DRD^* + Q^*𝖺Q`** from that of `Q'` and `Q`, for `u` with values in the
stabiliser of `𝔤^c` (which contains `G` and `G^c`). -/
theorem DeltaA_gauge_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (hQ : ∀ A c, SequenceAverages.Qseq S inN log (U.gauge u) (AdF1 u A) c =
      Ad (uC S u c) (SequenceAverages.Qseq S inN log U A c))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    SequenceOperators.DeltaA S hG inN log (U.gauge u) aa ΩD ha * AdL1 S u =
      AdL1 S u * SequenceOperators.DeltaA S hG inN log U aa ΩD ha := by
  refine LinearMap.ext fun A => ?_
  simp only [Module.End.mul_apply, SequenceOperators.DeltaA, LinearMap.add_apply, LinearMap.comp_apply, AdL1_apply]
  rw [constraintOp_gauge_of S hQ (aa : ℂ) A]
  have h1 : hessLin (((SequenceAverages.a0 S : ℝ) : ℂ)) hG ha (U.gauge u) (AdF1 u A) =
      AdF1 u (hessLin (((SequenceAverages.a0 S : ℝ) : ℂ)) hG ha U A) :=
    hessOp_gauge_of_mem_lieCStabilizer _ hG ha A U u huG
  rw [h1, SequenceOperators.Ds1L_apply, Ds1_gauge]
  have h2 := Rs_gauge_of S hG huG hQp aa ΩD (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)
  rw [show (AdF0 u (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)) =
      fun z => Ad (u z) (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A z) from rfl, h2,
    SequenceOperators.D0L_apply,
    show (fun x => Ad (u x) (SequenceOperators.Rs S hG inN log U aa ΩD
      (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A) x)) = AdF0 u (SequenceOperators.Rs S hG inN log U aa ΩD
        (Ds1 (((SequenceAverages.a0 S : ℝ) : ℂ)) U A)) from rfl, D0_gauge,
    SequenceOperators.D0L_apply, SequenceOperators.Ds1L_apply]
  funext μ x
  simp only [AdF1, Pi.add_apply, Ad_add]

/-- **The covariance of `Δ_𝖺 = Δ(U) + DRD^* + Q^*𝖺Q`**. -/
theorem DeltaA_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hg : ∀ j, j < S.k → ∀ y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1)),
      GoodAt (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S))
    (hl : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) κ,
      LoopsGood (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) κ (SequenceAverages.hS S))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD ha * AdL1 S u =
      AdL1 S u * SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha :=
  DeltaA_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge S U u hu (hY_of_good S U hg)) (Qseq_gauge S U u hu hg hl) aa ΩD ha

/-- The compression `Π₁` of the `1`-forms commutes with `Ad_u` for `u` with values in the stabiliser of `𝔤^c`. -/
lemma piF1_AdL1 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer) (ΩD : Set (Site (SequenceAverages.N0 S))) :
    SequenceOperators.piF1 hG ΩD * AdL1 S u = AdL1 S u * SequenceOperators.piF1 hG ΩD := by
  refine LinearMap.ext fun (B : Form1 N (SequenceAverages.N0 S)) => ?_
  funext μ x
  simp only [Module.End.mul_apply, AdL1_apply, AdF1, SequenceOperators.piF1, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : x ∈ SequenceOperators.bondsOf ΩD μ
  · simp only [Set.indicator_of_mem hx, proj_Ad_of_mem_lieCStabilizer hG (huG x)]
  · simp [Set.indicator_of_notMem hx, Ad]

/-- **`thm:propagators`(iii) for `G`, from the covariance of `Q'` and `Q`**: `G(U^u)Ad_u = Ad_uG(U)` for `u` with
values in the stabiliser of `𝔤^c` (which contains `G` and `G^c`). -/
theorem Gs_gauge_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN}
    (huG : ∀ x, u x ∈ G.lieCStabilizer)
    (hQp : ∀ lam y, SequenceOperators.Qpseq S inN log (U.gauge u) (fun z => Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y))
    (hQ : ∀ A c, SequenceAverages.Qseq S inN log (U.gauge u) (AdF1 u A) c =
      Ad (uC S u c) (SequenceAverages.Qseq S inN log U A c))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (A : Form1 N (SequenceAverages.N0 S)) :
    SequenceOperators.Gs S hG inN log (U.gauge u) aa ΩD ha (AdF1 u A) =
      AdF1 u (SequenceOperators.Gs S hG inN log U aa ΩD ha A) :=
  cinv_conj (SequenceOperators.piF1 hG ΩD) _ _ (AdL1 S u) (AdL1 S (fun x => (u x)⁻¹)) (AdL1_mul_inv S u)
    (AdL1_inv_mul S u) (piF1_AdL1 S hG huG ΩD) (DeltaA_gauge_of S hG huG hQp hQ aa ΩD ha) A

/-- **`thm:propagators`(iii) for `G`**: `G(U^u)Ad_u = Ad_uG(U)` for `u` with values in `G^c`, bounded on `Ad`,
when the averaged configurations of `U` satisfy `GoodAt` and `LoopsGood` at every level. -/
theorem Gs_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hg : ∀ j, j < S.k → ∀ y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1)),
      GoodAt (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) (SequenceAverages.hS S))
    (hl : ∀ j, j < S.k → ∀ (y : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1))) κ,
      LoopsGood (Mpow (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j)
        (up (SequenceAverages.hS S) S.mT S.k j y) κ (SequenceAverages.hS S))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 S))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (A : Form1 N (SequenceAverages.N0 S)) :
    SequenceOperators.Gs S hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa ΩD ha (AdF1 u A) =
      AdF1 u (SequenceOperators.Gs S hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha A) :=
  Gs_gauge_of S hG (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (huG x))
    (Qpseq_gauge S U u hu (hY_of_good S U hg)) (Qseq_gauge S U u hu hg hl) aa ΩD ha A

end SFCov

end CoreLean

end
