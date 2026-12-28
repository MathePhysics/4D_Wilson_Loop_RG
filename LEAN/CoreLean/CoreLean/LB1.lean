module

public import CoreLean.UnitFormFirstOp
public import CoreLean.VW4e2
public import CoreLean.PB1
public import CoreLean.WalkTrip3

@[expose] public section

/-! # `cor:landau-block-inverse`: the family of `Q(G_π - G)Q^*`, `𝔔_X` on a wide Dirichlet domain `Ω_D`, and the compressed inverse

BALABAN_CORE.tex, `cor:landau-block-inverse` (l. 10363–10377).
* `lb_Z`: (i) for families with the constants of `lem:local-units`(ii) (`Qh²`, `Q^*h̄²`, `(C_lf, ·, δ₀/4)`) and of the
  family of `G_π - G` of `lem:landau-walks`(ii) (`(θ_π, 1, δ_π)`, `δ_π = 2^{-18}δ₀`), the products `Qh²·(G_π - G)·Q^*h̄²`
  for the linked indices: `lem:walk-expansion-product`(i) twice, `(c₁(¼, δ_π)N''θ_πC_lf, 1, δ_π/2)` and then
  `(θ_Z, 2, δ_π/4)`; the separation `27(20 + 2R_W)L ≤ R` is that lemma's hypothesis (missing from the generic
  `LandauBlockInverseStatement`, FINDINGS 9 Dec 07:15).
* `QXT`, `qXT_localDomains`: `𝔔_X(□, r) = 𝔔_Y(□, r) ∩ 𝔔^γ_v(□, r)` on the torus (`𝔔^γ_v(□, r)` is everything for
  `r ≥ 1`); it is a family of local domains as an intersection of two.
* `ckern_inv_ring`, `qfq_kill`, `cinv_eq_shifted`: (ii) at the actual operators: if `Inv` is a two-sided inverse of
  `QFQ^* + Σ𝒵` (`F = cinv π_F X`, `Σ𝒵 = m a_c²(1 - π)`), then `cinv π (QFQ^*) = Inv∘π`; with `F = G_π`, the compressed
  inverse `(QG_πQ^*)^{-1}` of `Hop` is the shifted inverse after `π`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

open Classical in
/-- **The terms of the family of `𝒵 = Q(G_π - G)Q^*`**: `Q_{ι₁}h²·(G_π - G)_{ι₂}·Q^*_{ι₃}h̄²`. -/
abbrev lbKZ {IQ IP IQs : Type} {ωQ : IQ → RWalk hD RW} {ωP : IP → RWalk hD RW} {ωQs : IQs → RWalk hD RW}
    (KQ : IQ → Quad S N → F1 →L[ℂ] (LBond S → Mat)) (KP : IP → Quad S N → F1 →L[ℂ] F1)
    (KQs : IQs → Quad S N → (LBond S → Mat) →L[ℂ] F1) :
    Trip3 ωQ ωP ωQs → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  fun t Φ => (KQ t.1.1 Φ).comp ((KP t.1.2.1 Φ).comp (KQs t.1.2.2 Φ))

/-- **`cor:landau-block-inverse`(i)**: the products `Qh²·(G_π - G)·Q^*h̄²` for the linked indices. -/
theorem lb_Z (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β' : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hr1 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18) ≤ RM) (hr2 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2) ≤ RM)
    (hlog : 4 * Real.log S.L ≤ δ₀ / 2 ^ 18 / 2 * RM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Clf θπ : ℝ} {IQ IP IQs : Type}
    {ωQ : IQ → RWalk hD RW} {bQ : IQ → ℝ} {KQ : IQ → Quad S N → F1 →L[ℂ] (LBond S → Mat)}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F1 →L[ℂ] F1}
    {ωQs : IQs → RWalk hD RW} {bQs : IQs → ℝ} {KQs : IQs → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    (hQ : IsWalkFamily G (fieldKind1 β') (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ωQ bQ KQ)
    (hP : IsWalkFamily G sourceKind1 (fieldKind1 β') 𝔔 θπ 1 (δ₀ / 2 ^ 18) ωP bP KP)
    (hQs : IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ωQs bQs KQs) :
    let δπ := δ₀ / 2 ^ 18
    let θZ := (S.toContSeq).c1 (1 / 4) (δπ / 2) * (S.toContSeq).c1 (1 / 4) δπ * S.L * countN2 S.L RW ^ 2 *
      Clf ^ 2 * θπ
    let J := {t : IQ × IP × IQs // (ωQ t.1).Linked (ωP t.2.1) ∧ (ωP t.2.1).Linked (ωQs t.2.2)}
    let KZ := fun (t : J) (Φ : Quad S N) => (KQ t.1.1 Φ).comp ((KP t.1.2.1 Φ).comp (KQs t.1.2.2 Φ))
    (∃ bZ : J → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZ 2 (δπ / 4) (trip3W ωQ ωP ωQs) bZ KZ) ∧
      ∀ (Φ : Quad S N) (Qop : F1 →L[ℂ] (LBond S → Mat)) (Pop : F1 →L[ℂ] F1)
        (Qsop : (LBond S → Mat) →L[ℂ] F1), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion KQ Φ Qop → IsWalkExpansion KP Φ Pop → IsWalkExpansion KQs Φ Qsop →
        IsWalkExpansion KZ Φ (Qop.comp (Pop.comp Qsop)) := by
  intro δπ θZ J KZ
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β'
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have hδπ : 0 < δπ := by positivity
  have hRM0 : (0 : ℝ) ≤ RM := by positivity
  obtain ⟨Pi, -⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  -- `(G_π - G)·Q^*h̄²`
  have hQs1 := hQs.mono_rate dk.nonneg (show δπ ≤ δ₀ / 4 by
    exact div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num))
  obtain ⟨-, ωPQ, hcPQ, hfPQ, hxPQ⟩ := Pi (dataKind S) sourceKind1 (fieldKind1 β') dk sk1 fk1 𝔔 θπ Clf 1 0 δπ
    ωP bP KP ωQs bQs KQs hP hQs1 hδπ hr1 (by
      simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
      positivity)
  -- `Qh²·((G_π - G)·Q^*h̄²)`
  have hQ1 := hQ.mono_rate fk1.nonneg (show δπ / 2 ≤ δ₀ / 4 by
    show δ₀ / 2 ^ 18 / 2 ≤ δ₀ / 4
    rw [div_div]
    exact div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num))
  obtain ⟨-, ωZ', hcZ', hfZ', hxZ'⟩ := Pi (dataKind S) (fieldKind1 β') (dataKind S) dk fk1 dk 𝔔 Clf _ 1 1 (δπ / 2)
    ωQ bQ KQ ωPQ _ _ hQ1 hfPQ (by positivity) hr2 (by
      rw [show |((1 : ℤ) : ℝ)| = 1 by norm_num, mul_one]
      exact hlog)
  -- the indices
  have hlink : ∀ (a : IQ) (r : {r : IP × IQs // (ωP r.1).Linked (ωQs r.2)}),
      (ωQ a).Linked (ωPQ r) ↔ (ωQ a).Linked (ωP r.1.1) := fun a r =>
    RWalk.linked_congr rfl (RWalk.first_of_append (hcPQ r))
  let e : J ≃ {q : IQ × {r : IP × IQs // (ωP r.1).Linked (ωQs r.2)} // (ωQ q.1).Linked (ωPQ q.2)} :=
    { toFun := fun t => ⟨(t.1.1, ⟨(t.1.2.1, t.1.2.2), t.2.2⟩), (hlink _ _).2 t.2.1⟩
      invFun := fun q => ⟨(q.1.1, q.1.2.1.1, q.1.2.1.2), (hlink _ _).1 q.2, q.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hθ : (S.toContSeq).c1 (1 / 4) (δπ / 2) * (S.L : ℝ) ^ (1 : ℤ).natAbs * countN2 S.L RW * Clf *
      ((S.toContSeq).c1 (1 / 4) δπ * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * θπ * Clf) = θZ := by
    simp only [θZ, Int.natAbs_one, Int.natAbs_zero, pow_one, pow_zero]
    ring
  refine ⟨⟨_, ((hfZ'.equiv e).congr_params hθ (by norm_num)
    (show δπ / 2 / 2 = δπ / 4 by ring)).congr_walks' fun t => ?_⟩, fun Φ Qop Pop Qsop hΦ eQ eP eQs => ?_⟩
  · rw [hcZ', hcPQ]
    rfl
  · exact (hxZ' Φ Qop _ hΦ eQ (hxPQ Φ Pop Qsop hΦ eP eQs)).equiv e

/-! ### `𝔔_X` on the torus -/

variable (G) in
/-- **`𝔔_X`** (`cor:landau-block-inverse`) on the torus: `𝔔_Y(□, r) ∩ 𝔔^γ_v(□, r)`; the quadruples whose configuration
lies in `𝔔_Y(□, r)` (which depends on the configuration only) and which lie in `𝔔^γ_v(□)` if `r = 0`. -/
def QXT (ccube cE : ℝ) (RX : ℕ) (γ β : ℝ) : DomFamily (S := S) (hM := hM) (hR := hR) (N := N) := fun q r =>
  QY (hM := hM) (hR := hR) G ccube cE RX q r ∩ QvT (hM := hM) (hR := hR) G ccube γ β q r

omit [NeZero N] in
/-- **The intersection of two families of local domains** is one. -/
theorem IsLocalDomains.inter {𝔔₁ 𝔔₂ : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h₁ : IsLocalDomains G 𝔔₁) (h₂ : IsLocalDomains G 𝔔₂) :
    IsLocalDomains G (fun q r => 𝔔₁ q r ∩ 𝔔₂ q r) := by
  refine ⟨fun q r Φ Φ' hE => and_congr (h₁.1 q r Φ Φ' hE) (h₂.1 q r Φ Φ' hE), fun q r U v hv hΦ => ?_⟩
  filter_upwards [h₁.2 q r U v hv hΦ.1, h₂.2 q r U v hv hΦ.2] with v' h1 h2 hv'
  exact ⟨h1 hv', h2 hv'⟩

omit [NeZero N] in
/-- `𝔔_Y` depends on the configuration only. -/
lemma qY_U {ccube cE : ℝ} {RX : ℕ} (q : Cube S hM hR) (r : ℕ) {Φ Φ' : Quad S N} (h : Φ.U = Φ'.U) :
    Φ ∈ QY (hM := hM) (hR := hR) G ccube cE RX q r ↔ Φ' ∈ QY (hM := hM) (hR := hR) G ccube cE RX q r := by
  unfold QY QSmall
  split_ifs <;> simp [h]

theorem qXT_localDomains (hG : G.LieInput) {ccube cE : ℝ} (hcE : cE ≤ 1 / 256) (hcEc : cE ≤ ccube)
    (hc : ccube ≤ 1 / 256) (RX : ℕ) (γ β : ℝ) :
    IsLocalDomains G (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) :=
  IsLocalDomains.inter (qY_localDomains hG hcE hcEc RX) (qvT_localDomains hG hc γ β)

omit [NeZero N] in
lemma qXT_sub_qvT {ccube cE : ℝ} {RX : ℕ} {γ β : ℝ} (q : Cube S hM hR) (r : ℕ) :
    QXT (hM := hM) (hR := hR) G ccube cE RX γ β q r ⊆ QvT (hM := hM) (hR := hR) G ccube γ β q r :=
  Set.inter_subset_right

omit [NeZero N] in
lemma qXT_sub_qY {ccube cE : ℝ} {RX : ℕ} {γ β : ℝ} (q : Cube S hM hR) (r : ℕ) :
    QXT (hM := hM) (hR := hR) G ccube cE RX γ β q r ⊆ QY (hM := hM) (hR := hR) G ccube cE RX q r :=
  Set.inter_subset_left

omit [NeZero N] in
lemma qXT_reset {ccube cE : ℝ} {RX : ℕ} {γ β : ℝ} (q : Cube S hM hR) (r : ℕ) (Φ : Quad S N)
    (hΦ : Φ ∈ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q r) :
    Quad.ofPair Φ.U 0 ∈ QY (hM := hM) (hR := hR) G ccube cE RX q r :=
  (qY_U q r (Φ := Φ) (Φ' := Quad.ofPair Φ.U 0) rfl).1 hΦ.1

omit [NeZero N] in
lemma qY_sub_qu {ccube cE : ℝ} {RX : ℕ} (q : Cube S hM hR) (r : ℕ) :
    QY (hM := hM) (hR := hR) G ccube cE RX q r ⊆ Qu (hM := hM) (hR := hR) G ccube q r := by
  unfold QY Qu
  split_ifs <;> simp_all

/-! ### The compressed inverse of `QFQ^*` -/

/-- **The ring algebra of the shifted inverse** on the range of a projection `r`: if `p = pr = rp` is idempotent,
`t = pt = tp`, `z p = p z = 0`, and `(t + z)i = r = i(t + z)`, then `ptp + 1 - p` has the two-sided inverse
`pi + 1 - p`, and `p(pi + 1 - p) = ip = pi`. -/
lemma ckern_inv_ring {R : Type*} [Ring R] {p t z i r : R} (hp : p * p = p) (hpr : p * r = p) (hrp : r * p = p)
    (hzp : z * p = 0) (hpz : p * z = 0) (hpt : p * t = t) (htp : t * p = t) (h1 : (t + z) * i = r)
    (h2 : i * (t + z) = r) :
    (p * t * p + (1 - p)) * (p * i + (1 - p)) = 1 ∧ (p * i + (1 - p)) * (p * t * p + (1 - p)) = 1 ∧
      p * (p * i + (1 - p)) = i * p ∧ i * p = p * i := by
  have hap : (t + z) * p = t := by rw [add_mul, htp, hzp, add_zero]
  have hpa : p * (t + z) = t := by rw [mul_add, hpt, hpz, add_zero]
  have hti : t * i = p := by rw [← hpa, mul_assoc, h1, hpr]
  have hit : i * t = p := by rw [← hap, ← mul_assoc, h2, hrp]
  have hip : i * p = p * i := by rw [← hti, ← mul_assoc, hit, hti]
  have hptp : p * t * p = t := by rw [hpt, htp]
  have h1p : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hp1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have h11 : (1 - p) * (1 - p) = 1 - p := by rw [mul_sub, mul_one, h1p, sub_zero]
  have ht1 : t * (1 - p) = 0 := by rw [mul_sub, mul_one, htp, sub_self]
  have h1t : (1 - p) * t = 0 := by rw [← hpt, ← mul_assoc, h1p, zero_mul]
  have hi1 : i * (1 - p) = (1 - p) * i := by rw [mul_sub, sub_mul, mul_one, one_mul, hip]
  refine ⟨?_, ?_, ?_, hip⟩
  · rw [hptp, add_mul, mul_add, mul_add, ← mul_assoc t p, htp, hti, ht1, ← mul_assoc (1 - p) p, h1p, zero_mul, h11]
    abel
  · rw [hptp, add_mul, mul_add, mul_add, mul_assoc p i t, hit, hp, mul_assoc p i (1 - p), hi1, ← mul_assoc p (1 - p),
      hp1, zero_mul, h1t, h11]
    abel
  · rw [mul_add, ← mul_assoc, hp, hp1, add_zero, hip]

variable (hG : G.LieInput)

/-- **`QFQ^*` kills the data with values in the complement of `𝔤^c`**, for `F = cinv π_F X` (as `yact_kill`). -/
lemma qfq_kill (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (lg : (Matrix (Fin N) (Fin N) ℂ)ˣ → Mat)
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S inN lg U (piF1 hG D x) c ∈ G.lieC)
    (ν : LBond S → Mat) (hν : ∀ c, piProj hG (ν c) = 0) :
    Qseq S inN lg U (cinv (piF1 hG D) X (QseqStar S inN lg U ν)) = 0 := by
  have hpair : ∀ A : F1,
      pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (piF1 hG D (QseqStar S inN lg U ν)) A = 0 := fun A => by
    rw [CriticalSequence.piF1_symm hG D, QseqStar_spec, pairLB_apply']
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ntr_mul_comm, ntr_mul_of_proj_zero hG (hν c) (hQ A c), mul_zero]
  have hzero : piF1 hG D (QseqStar S inN lg U ν) = 0 :=
    (pairForm1_nondegenerate (a0_pos S)).1 _ hpair
  rw [cinv_of_P_zero _ _ hzero, map_zero]

/-- **The compressed inverse of `QFQ^*` is the shifted inverse after `π`**, `F = cinv π_F X`, and the shifted inverse
commutes with `π`: for the inverse `Inv` of `QFQ^* + Σ𝒵` on the layer bonds with both ends in `Ω_D`, and `π` on these
bonds. -/
theorem cinv_eq_shifted_and_comm (m : ℝ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM U (piF1 hG D x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD) Inv) :
    cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) =
        (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * BlockFormDirichlet.piRet hG S ΩD ∧
      (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * BlockFormDirichlet.piRet hG S ΩD =
        BlockFormDirichlet.piRet hG S ΩD * (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) := by
  set B := BlockFormDirichlet.retainedLayerBonds S ΩD
  set p := BlockFormDirichlet.piRet hG S ΩD with hpdef
  set t := Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ QseqStar S (fun _ => True) logM U
  set z : Module.End ℂ (LBond S → Mat) := (zsum hG m hD : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat))
  set i : Module.End ℂ (LBond S → Mat) := (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat))
  let r : Module.End ℂ (LBond S → Mat) := (restrBonds (N := N) B : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat))
  have hr1 : ∀ (f : LBond S → Mat) {c : LBond S}, c ∈ B → r f c = f c := fun f c hc =>
    (restr_apply B f c).trans (ite_eq_left hc)
  have hr0 : ∀ (f : LBond S → Mat) {c : LBond S}, c ∉ B → r f c = 0 := fun f c hc =>
    (restr_apply B f c).trans (ite_eq_right hc)
  have hp1 : ∀ (f : LBond S → Mat) {c : LBond S}, c ∈ B → p f c = piProj hG (f c) := fun f c hc =>
    BlockFormDirichlet.piRet_of_mem hG hc f
  have hp0 : ∀ (f : LBond S → Mat) {c : LBond S}, c ∉ B → p f c = 0 := fun f c hc =>
    BlockFormDirichlet.piRet_of_notMem hG hc f
  have hmem : ∀ v c, t v c ∈ G.lieC := fun v c => by
    show Qseq S (fun _ => True) logM U (cinv (piF1 hG D) X _) c ∈ G.lieC
    rw [cinv_apply]
    exact hQ _ c
  have hpmem : ∀ f c, p f c ∈ G.lieC := fun f c => by
    by_cases hc : c ∈ B
    · rw [hp1 f hc]
      exact proj_mem hG (f c)
    · rw [hp0 f hc]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hp : p * p = p := LinearMap.ext fun f => (show p (p f) = p f from BlockFormDirichlet.piRet_idem hG f)
  have hpr : p * r = p := LinearMap.ext fun f => funext fun c => by
    show p (r f) c = p f c
    by_cases hc : c ∈ B
    · rw [hp1 _ hc, hp1 _ hc, hr1 f hc]
    · rw [hp0 _ hc, hp0 _ hc]
  have hrp : r * p = p := LinearMap.ext fun f => funext fun c => by
    show r (p f) c = p f c
    by_cases hc : c ∈ B
    · rw [hr1 _ hc]
    · rw [hr0 _ hc, hp0 _ hc]
  have hpt : p * (r * (t * r)) = r * (t * r) := LinearMap.ext fun f => funext fun c => by
    show p (r (t (r f))) c = r (t (r f)) c
    by_cases hc : c ∈ B
    · rw [hp1 _ hc, hr1 _ hc, RelativeAverage.piProj_self hG (hmem _ c)]
    · rw [hp0 _ hc, hr0 _ hc]
  have htp' : t * p = t * r := LinearMap.ext fun f => by
    have hk := qfq_kill hG (fun _ => True) logM U D X hQ (r f - p f) (fun c => by
      show piProj hG (r f c - p f c) = 0
      by_cases hc : c ∈ B
      · rw [hr1 _ hc, hp1 _ hc, proj_sub' hG, piProj_idem, sub_self]
      · rw [hr0 _ hc, hp0 _ hc, sub_zero]
        simpa using proj_smul hG 0 (0 : Mat))
    rw [map_sub, map_sub, map_sub, sub_eq_zero] at hk
    exact hk.symm
  have htp : r * (t * r) * p = r * (t * r) := by rw [mul_assoc, mul_assoc, hrp, htp']
  have hzp : r * (z * r) * p = 0 := LinearMap.ext fun f => funext fun c => by
    rw [mul_assoc, mul_assoc, hrp]
    show r (z (p f)) c = 0
    by_cases hc : c ∈ B
    · rw [hr1 _ hc]
      exact zsum_of_lieC hG m hD (hpmem f) (cm_mem_of_retained hc)
    · exact hr0 _ hc
  have hpz : p * (r * (z * r)) = 0 := LinearMap.ext fun f => funext fun c => by
    show p (r (z (r f))) c = 0
    by_cases hc : c ∈ B
    · rw [hp1 _ hc, hr1 _ hc]
      show piProj hG (zsum hG m hD (r f) c) = 0
      rw [zsum_apply hG m hD (r f) (cm_mem_of_retained hc), proj_smul hG, proj_sub' hG, piProj_idem, sub_self, smul_zero]
    · exact hp0 _ hc
  have h1' : (r * (t * r) + r * (z * r)) * i = r := LinearMap.ext fun f => by
    show r (t (r (i f))) + r (z (r (i f))) = r f
    rw [← map_add]
    exact congrArg (fun T => T f) hInv.right
  have h2' : i * (r * (t * r) + r * (z * r)) = r := LinearMap.ext fun f => by
    show i (r (t (r f)) + r (z (r f))) = r f
    rw [← map_add]
    exact congrArg (fun T => T f) hInv.left
  obtain ⟨k1, k2, k3, k4⟩ := ckern_inv_ring hp hpr hrp hzp hpz hpt htp h1' h2'
  have hker : ckern p t = p * (r * (t * r)) * p + (1 - p) := by
    show p * t * p + (1 - p) = _
    rw [mul_assoc p (r * (t * r)) p, htp, ← mul_assoc p r, hpr, ← mul_assoc p t r, mul_assoc p t p, htp', ← mul_assoc]
  let u : (Module.End ℂ (LBond S → Mat))ˣ := ⟨ckern p t, p * i + (1 - p), hker ▸ k1, hker ▸ k2⟩
  have hinv : Ring.inverse (ckern p t) = p * i + (1 - p) := Ring.inverse_unit u
  refine ⟨?_, k4⟩
  show p * Ring.inverse (ckern p t) = i * p
  rw [hinv, k3]

/-- The first statement of `cinv_eq_shifted_and_comm`. -/
theorem cinv_eq_shifted (m : ℝ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S))) (X : Module.End ℂ F1)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM U (piF1 hG D x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD) Inv) :
    cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG D) X ∘ₗ
      QseqStar S (fun _ => True) logM U) =
        (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * BlockFormDirichlet.piRet hG S ΩD :=
  (cinv_eq_shifted_and_comm hG m hD U D X hQ Inv hInv).1

/-- **The inverse on the retained bonds does not distinguish the two projections**: `Inv` reads its argument at the
retained bonds only, where `π` on these bonds is the projection onto `𝔤^c`. -/
lemma IsInvOn.app_piRet {ΩD : Set (Tor (ellT S.L S.mT))} {A Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hInv : IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) A Inv) (ν : LBond S → Mat) :
    Inv (BlockFormDirichlet.piRet hG S ΩD ν) = Inv (projD hG S ν) := by
  set B := BlockFormDirichlet.retainedLayerBonds S ΩD
  have h : restrBonds (N := N) B (BlockFormDirichlet.piRet hG S ΩD ν) = restrBonds B (projD hG S ν) := by
    funext c
    rw [restr_apply, restr_apply]
    by_cases hc : c ∈ B
    · rw [ite_eq_left hc, ite_eq_left hc, BlockFormDirichlet.piRet_of_mem hG hc, projD_apply]
    · rw [ite_eq_right hc, ite_eq_right hc]
  have e : ∀ x, Inv x = restrBonds B (Inv (restrBonds B x)) := fun x => congrArg (fun T => T x) hInv.supp
  rw [e, h, ← e]

end WalkFamilies
end CoreLean

end
