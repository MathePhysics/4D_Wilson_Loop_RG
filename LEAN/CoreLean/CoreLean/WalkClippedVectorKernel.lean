import CoreLean.WalkClippedOperatorUnits
import CoreLean.WalkVecLocalD

/-! Small-field value and derivative bounds for a vector Green operator
on a clipped walk cube. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The cube estimates in the units of the fine lattice, also for a
source with a covariant divergence. -/
structure ClippedVectorKernel (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (Bv Bg : ℝ) : Prop where
  values : ∀ {y y' z : Site (SequenceAverages.N0 T)}, y ∈ detB T.toDomSeq →
    y' ∈ detB T.toDomSeq → z ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y →
    ∀ {J : Form1 N (SequenceAverages.N0 T)}
      {K : Fin 4 → Form1 N (SequenceAverages.N0 T)} {F Γ : ℝ}, 0 ≤ F → 0 ≤ Γ →
      (∀ k x, (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x y' : ℝ) → J k x = 0) →
      (∀ μ k x, (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x y' : ℝ) → K μ k x = 0) →
      (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
      √(nsq fun k => P (J + DsUc U K) k z) ≤
        SequenceAverages.a0 T ^ 2 *
          (Bv * Real.exp (-(7 / 8 * dsf1 T N * T.dF y y')) *
            ((T.L : ℝ) ^ (2 * T.toDomSeq.sc y) * F + (T.L : ℝ) ^ T.toDomSeq.sc y * Γ))
  gradient : ∀ {y y' z : Site (SequenceAverages.N0 T)}, y ∈ detB T.toDomSeq →
    y' ∈ detB T.toDomSeq → z ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y →
    ∀ {J : Form1 N (SequenceAverages.N0 T)} {F : ℝ}, 0 ≤ F →
      (∀ k x, (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x y' : ℝ) → J k x = 0) →
      (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4,
      √(nsq fun k => Dfw ((SequenceAverages.a0 T : ℝ) : ℂ) U ν (P J k) z) ≤
        SequenceAverages.a0 T *
          (Bg * Real.exp (-(7 / 8 * dsf1 T N * T.dF y y')) * ((T.L : ℝ) ^ T.toDomSeq.sc y * F))

private theorem piF1_DsUc_agree {T : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    {D : Set (Site (SequenceAverages.N0 T))} {U U' : Config N (SequenceAverages.N0 T)}
    (h : ∀ μ x, x ∈ nearD T D → U μ x = U' μ x) (K : Fin 4 → Form1 N (SequenceAverages.N0 T)) :
    piF1 hG D (DsUc U K) = piF1 hG D (DsUc U' K) := by
  funext μ x
  by_cases hx : x ∈ bondsOf D μ
  · have he : DsUc U K μ x = DsUc U' K μ x := by
      unfold DsUc
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hnear : x - unit _ ν ∈ nearD T D := by
        refine ⟨x, hx.1, ?_⟩
        have hu := dinf_add_unit (x - unit (SequenceAverages.N0 T) ν) ν
        rwa [sub_add_cancel, Blocks.dinf_comm] at hu
      simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, h ν _ hnear]
    rw [piF1_apply_mem T hG _ hx.1 hx.2, piF1_apply_mem T hG _ hx.1 hx.2]
    exact congrArg (piProj hG) he
  · change (bondsOf D μ).indicator (fun z => piProj hG (DsUc U K μ z)) x =
      (bondsOf D μ).indicator (fun z => piProj hG (DsUc U' K μ z)) x
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

set_option maxHeartbeats 4000000 in
/-- The estimates of the local vector Green operator hold with the
actual clipped wide domain. The configuration used in the local gauge
may be specified by agreement near the retained sites. -/
theorem clipped_cube_vector_estimates_of_agree (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
              let ρ := dsf1 T N
              let Cs := CsV T N (dsf0 T) α
                (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
              let CN := 864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8
              ClippedVectorKernel T U (GsD T hG (fun _ => True)
                (fun W => LogM (W : Mat)) U 1 D
                (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne'))
                (Cv T ρ Cs CN) (Cg T ρ Cs CN α) := by
  obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
    Gs_bounds_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let Uc : Config N (SequenceAverages.N0 T) := U
  obtain ⟨hW, B, u, huG, hBc, hreg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U V hUV hα₀ hα₁ hα hsmall
  let U' := (cfgX (truncD T D B)).gauge u
  have hUU (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) :
      Uc μ x = U' μ x := by
    change U μ x = U' μ x
    rw [hU μ x hx]
    have ht : truncD T D B μ x = B μ x := truncD_of_mem hx
    exact congrArg (fun X : Mat => u x * expU (Complex.I • X) *
      (u (x + unit (SequenceAverages.N0 T) μ))⁻¹) ht.symm
  have hTl : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h2 : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  let ha₀ := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne'
  have hfr := GsD_frame hG T hRM (hn_of_mM T (hm₀.trans hm)) hW hUU 1 ha₀
  obtain ⟨hvalues, hgradient⟩ := hGs T hTl hm hTr B α D hW.hwide hreg
    (by dsimp [α]; positivity) ha' hBc u huG
  have hu (x : Site (SequenceAverages.N0 T)) : (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (huG x)
  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D ha₀
  let E : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := piF1 hG D
  have hp (f : Form1 N (SequenceAverages.N0 T)) : P (E f) = P f :=
    cinv_P (piF1_idem hG D) f
  have hz (J : Form1 N (SequenceAverages.N0 T)) (i : Fin 4)
      (x : Site (SequenceAverages.N0 T)) (hx : x ∉ D) : P J i x = 0 :=
    GsD_out hG T U' 1 D ha₀ J i hx
  dsimp only
  rw [hfr]
  change ClippedVectorKernel T Uc P _ _
  constructor
  · intro y y' z hy hy' hz' J K F Γ hF hΓ hJs hKs hJb hKb
    let g : Site (SequenceAverages.N0 T) → Matˣ := fun x => (u x)⁻¹
    have hJ₂ : AdF1 (n := SequenceAverages.N0 T) u (AdF1 g J) = J :=
      AdF1_inv_cancel u J
    have hK₂ : (fun i => AdF1 (n := SequenceAverages.N0 T) u (AdF1 g (K i))) = K :=
      funext fun i => AdF1_inv_cancel u (K i)
    have key := hvalues hy hy' hz' (J := AdF1 g J) (K := fun i => AdF1 g (K i)) hF hΓ
      (fun k x hx => by change Ad (g x) (J k x) = 0; rw [hJs k x hx]; simp [Ad])
      (fun i k x hx => by change Ad (g x) (K i k x) = 0; rw [hKs i k x hx]; simp [Ad])
      (fun x => (nsq_AdF1_inv u hu J x).le.trans (hJb x))
      (fun i x => (nsq_AdF1_inv u hu (K i) x).le.trans (hKb i x))
    rw [hJ₂, hK₂] at key
    have heq : P (J + DsUc Uc K) = P (J + DsUc U' K) := by
      have hs : E (DsUc Uc K) = E (DsUc U' K) := piF1_DsUc_agree (T := T) hG hUU K
      have hE : E (J + DsUc Uc K) = E (J + DsUc U' K) := by
        rw [map_add E, map_add E, hs]
      exact (hp _).symm.trans ((congrArg P hE).trans (hp _))
    rw [heq]
    exact key
  · intro y y' z hy hy' hz' J F hF hJs hJb ν
    let g : Site (SequenceAverages.N0 T) → Matˣ := fun x => (u x)⁻¹
    have hJ₂ : AdF1 (n := SequenceAverages.N0 T) u (AdF1 g J) = J :=
      AdF1_inv_cancel u J
    have key := hgradient hy hy' hz' (J := AdF1 g J) hF
      (fun k x hx => by change Ad (g x) (J k x) = 0; rw [hJs k x hx]; simp [Ad])
      (fun x => (nsq_AdF1_inv u hu J x).le.trans (hJb x)) ν
    have hsource : AdF1 (n := SequenceAverages.N0 T) u (AdF1 g J) + DsUc U' 0 = J := by
      rw [hJ₂]
      funext i x
      simp [DsUc, Dbw, Ad]
    rw [hsource] at key
    have hdiff : (fun k => Dfw ((SequenceAverages.a0 T : ℝ) : ℂ) Uc ν (P J k) z) =
        fun k => Dfw ((SequenceAverages.a0 T : ℝ) : ℂ) U' ν (P J k) z :=
      funext fun k => Dfw_frame_eq T hUU _ ν (hz J k) z
    rw [hdiff]
    simpa only [mul_zero, add_zero] using key

/-- Local Hilbert–Schmidt bounds for the Green operator and its gradient.
The differentiation spacing can be chosen independently of the spacing
of the Green operator, so the same bounds apply in physical and lattice units. -/
def ClippedVectorL2Kernel (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (ρ Cs : ℝ) : Prop :=
  ∀ {y y' : Site (SequenceAverages.N0 T)}, y ∈ detB T.toDomSeq → y' ∈ detB T.toDomSeq →
    ∀ (spacing : ℝ), 0 < spacing →
    ∀ (J : Form1 N (SequenceAverages.N0 T)) (K : Fin 4 → Form1 N (SequenceAverages.N0 T)),
      (∀ k x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y' → J k x = 0) →
      (∀ μ k x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y' → K μ k x = 0) →
    ∀ (h : Site (SequenceAverages.N0 T) → ℝ) (H : ℝ), 0 ≤ H →
      (∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → h x = 0) → (∀ x, |h x| ≤ H) →
      let div : Form1 N (SequenceAverages.N0 T) := fun i => ∑ μ : Fin 4, Dbw (spacing : ℂ) U μ (K μ i)
      let v := P (J + div)
      let B := (Real.exp (2 * ρ) * Real.exp (-(ρ * T.dF y y')) * H) *
        (Cs * Real.exp (2 * ρ) * (spacing * (T.L : ℝ) ^ T.toDomSeq.sc y' *
          √(∑ x, nsq fun k => J k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))
      √(∑ x, h x ^ 2 * nsq fun k => v k x) ≤
        SequenceAverages.a0 T ^ 2 / spacing * (T.L : ℝ) ^ T.toDomSeq.sc y * B ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw (spacing : ℂ) U ν (v k) x) ≤
        SequenceAverages.a0 T ^ 2 / spacing ^ 2 * (3 * T.L * B)

set_option maxHeartbeats 650000 in
/-- Rescale the gauge-transformed vector Green bounds from unit
stencils to any positive physical spacing. -/
theorem vector_l2_kernel_of_gauge_rows (T : SeqDom)
    (Uc U' : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    (u : Site (SequenceAverages.N0 T) → Matˣ)
    {ρ C : ℝ}
    (hAgree : ∀ J K, P (J + DsUc Uc K) = P (J + DsUc U' K))
    (hGradAgree : ∀ J (ν k : Fin 4) (x : Site (SequenceAverages.N0 T)),
      Dfw 1 Uc ν (P J k) x = Dfw 1 U' ν (P J k) x)
    (hLocal : ∀ {y p : Site (SequenceAverages.N0 T)},
      y ∈ detB T.toDomSeq → p ∈ detB T.toDomSeq →
      ∀ (J : Form1 N (SequenceAverages.N0 T)) (K : Fin 4 → Form1 N (SequenceAverages.N0 T)),
        (∀ k x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc p) p → J k x = 0) →
        (∀ ν k x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc p) p → K ν k x = 0) →
        ∀ (h : Site (SequenceAverages.N0 T) → ℝ) (H : ℝ), 0 ≤ H →
          (∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → h x = 0) →
          (∀ x, |h x| ≤ H) →
          let v := P (AdF1 u J + DsUc U' (fun i => AdF1 u (K i)))
          let W := Real.exp (2 * ρ) * Real.exp (-(ρ * T.dF y p)) * H
          let I := C * Real.exp (2 * ρ) * ((T.L : ℝ) ^ T.toDomSeq.sc p *
            √(∑ x, nsq fun k => AdF1 u J k x) +
            √(∑ x, ∑ ν : Fin 4, nsq fun k => AdF1 u (K ν) k x))
          √(∑ x, h x ^ 2 * nsq fun k => v k x) ≤
            SequenceAverages.a0 T ^ 2 * ((T.L : ℝ) ^ T.toDomSeq.sc y *
              Real.exp (2 * ρ) * Real.exp (-(ρ * T.dF y p)) * H * I) ∧
          √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 U' ν (v k) x) ≤
            SequenceAverages.a0 T ^ 2 * (3 * T.L * W * I)) :
    ClippedVectorL2Kernel T Uc P ρ C := by
  intro y y' hy hy' s hs J K hJs hKs h H hH hhs hhb
  let Js : Form1 N (SequenceAverages.N0 T) := (s : ℂ) • J
  let g : Site (SequenceAverages.N0 T) → Matˣ := fun x => (u x)⁻¹
  have hJ₂ : AdF1 (n := SequenceAverages.N0 T) u (AdF1 g Js) = Js :=
    AdF1_inv_cancel u Js
  have hK₂ : (fun i => AdF1 (n := SequenceAverages.N0 T) u (AdF1 g (K i))) = K :=
    funext fun i => AdF1_inv_cancel u (K i)
  have hKs' : ∀ μ k x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y' → AdF1 g (K μ) k x = 0 := by
    intro μ k x hx
    change Ad (g x) (K μ k x) = 0
    rw [hKs μ k x hx]
    simp [Ad]
  have hJs' : ∀ k x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y' → AdF1 g Js k x = 0 := by
    intro k x hx
    change Ad (g x) ((s : ℂ) • J k x) = 0
    rw [hJs k x hx, smul_zero]
    simp [Ad]
  obtain ⟨hval, hgrad⟩ := @hLocal y y' hy hy' (AdF1 g Js) (fun i => AdF1 g (K i))
    hJs' hKs' h H hH hhs hhb
  rw [hJ₂, hK₂] at hval hgrad
  have hK_apply (i : Fin 4) : AdF1 u (AdF1 g (K i)) = K i := AdF1_inv_cancel u (K i)
  let v := P (Js + DsUc U' K)
  have heq : P (Js + DsUc Uc K) = v := hAgree Js K
  have hdiff (ν : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      (fun k => Dfw 1 Uc ν (v k) x) = fun k => Dfw 1 U' ν (v k) x :=
    funext fun k => hGradAgree (Js + DsUc U' K) ν k x
  have hsource : P (J + (fun i => ∑ μ : Fin 4, Dbw (s : ℂ) Uc μ (K μ i))) = (s : ℂ)⁻¹ • v := by
    have he : (fun i => ∑ μ : Fin 4, Dbw (s : ℂ) Uc μ (K μ i)) =
        (s : ℂ)⁻¹ • DsUc Uc K := by
      funext i x
      simp only [DsUc, Finset.sum_apply, Dbw_scale (s : ℂ), Pi.smul_apply, Finset.smul_sum]
    have hc : (s : ℂ)⁻¹ * (s : ℂ) = 1 :=
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
    rw [← heq, ← map_smul, smul_add, he]
    simp only [Js, smul_smul, hc, one_smul]
  have hJnorm : √(∑ x, nsq fun k => Js k x) = s * √(∑ x, nsq fun k => J k x) := by
    simp_rw [Js, nsq, Pi.smul_apply, RegularAverages.hs2_smul, Complex.norm_real,
      Real.norm_of_nonneg hs.le, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [hJnorm] at hval hgrad
  change (√(∑ x, h x ^ 2 * nsq fun k =>
      P (J + (fun i => ∑ μ : Fin 4, Dbw (s : ℂ) Uc μ (K μ i))) k x) ≤ _) ∧
    (√(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw (s : ℂ) Uc ν
      (P (J + (fun i => ∑ μ : Fin 4, Dbw (s : ℂ) Uc μ (K μ i))) k) x) ≤ _)
  rw [hsource]
  constructor
  · have hn : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
    simp_rw [nsq, Pi.smul_apply, RegularAverages.hs2_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hs.le, ← Finset.mul_sum, mul_left_comm (h _ ^ 2) (s⁻¹ ^ 2),
      ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg s⁻¹), Real.sqrt_sq hn]
    refine (mul_le_mul_of_nonneg_left hval hn).trans_eq ?_
    simp only [div_eq_mul_inv, nsq, hK_apply]
    ring
  · have hscale (ν : Fin 4) (x : Site (SequenceAverages.N0 T)) :
        (fun k => Dfw (s : ℂ) Uc ν (((s : ℂ)⁻¹ • v) k) x) =
          fun k => (((s ^ 2)⁻¹ : ℝ) : ℂ) • Dfw 1 U' ν (v k) x := by
      have hc : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ = (((s ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast
        rw [← inv_pow, pow_two]
      simp only [Pi.smul_apply, Dfw_scale (s : ℂ), Dfw_one_smul, smul_smul, hc]
      exact congrArg (fun f k => (((s ^ 2)⁻¹ : ℝ) : ℂ) • f k) (hdiff ν x)
    simp_rw [hscale, nsq, RegularAverages.hs2_smul, ← Finset.mul_sum]
    have hs' : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg s)
    rw [Complex.norm_real, Real.norm_of_nonneg hs']
    simp_rw [mul_left_comm (h _ ^ 2) (((s ^ 2)⁻¹) ^ 2), ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg ((s ^ 2)⁻¹)), Real.sqrt_sq hs']
    refine (mul_le_mul_of_nonneg_left hgrad hs').trans_eq ?_
    simp only [div_eq_mul_inv, nsq, hK_apply]
    ring

set_option maxHeartbeats 900000 in
-- Rescale the source and the output in the Hilbert–Schmidt norm.
/-- The local Hilbert–Schmidt bounds for values and forward differences
on the retained cube, also for sources with a physical backward divergence. -/
theorem clipped_cube_vector_l2_of_agree (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
              let ρ := dsf1 T N
              let Cs := CsV T N (dsf0 T) α
                (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
              let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
                (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
              ClippedVectorL2Kernel T U P ρ Cs := by
  obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
    Gs_l2_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let Uc : Config N (SequenceAverages.N0 T) := U
  obtain ⟨hW, B, u, huG, hBc, hreg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U V hUV hα₀ hα₁ hα hsmall
  let U' := (cfgX (truncD T D B)).gauge u
  have hUU (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) :
      Uc μ x = U' μ x := by
    change U μ x = U' μ x
    rw [hU μ x hx]
    exact congrArg (fun X : Mat => u x * expU (Complex.I • X) *
      (u (x + unit (SequenceAverages.N0 T) μ))⁻¹) (truncD_of_mem hx : truncD T D B μ x = B μ x).symm
  have hTl : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h2 : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  let ha₀ := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne'
  have hfr := GsD_frame hG T hRM (hn_of_mM T (hm₀.trans hm)) hW hUU 1 ha₀
  have hlocal := @hGs T hTl hm hTr B α D hW.hwide hreg (by dsimp [α]; positivity) ha' hBc u huG
  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D ha₀
  have hAgree (J : Form1 N (SequenceAverages.N0 T)) (K : Fin 4 → Form1 N (SequenceAverages.N0 T)) :
      P (J + DsUc Uc K) = P (J + DsUc U' K) := by
    let E := piF1 hG D
    have hs := piF1_DsUc_agree (T := T) hG hUU K
    have he : E (J + DsUc Uc K) = E (J + DsUc U' K) := by rw [map_add, map_add, hs]
    exact (cinv_P (piF1_idem hG D) _).symm.trans
      ((congrArg P he).trans (cinv_P (piF1_idem hG D) _))
  have hGradAgree (J : Form1 N (SequenceAverages.N0 T)) (ν k : Fin 4)
      (x : Site (SequenceAverages.N0 T)) :
      Dfw 1 Uc ν (P J k) x = Dfw 1 U' ν (P J k) x :=
    Dfw_frame_eq T hUU 1 ν (fun z hz => GsD_out hG T U' 1 D ha₀ J k hz) x
  dsimp only
  rw [hfr]
  intro y p
  exact @vector_l2_kernel_of_gauge_rows _ _ T Uc U' P u _ _ hAgree hGradAgree hlocal y p

end WalkLocal
end CoreLean
