import CoreLean.WalkVectorDirichletHolderSourceOps

/-! The small-field Hölder bounds for a differentiated source. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SFBox.SeqDomBox CompressedInverse SequenceOperators VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The unit-spacing sum of signed source differences. -/
noncomputable def vectorSignedDivergence (d : Bool) (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (K : Fin 4 → Form1 N (SequenceAverages.N0 T)) :
    Form1 N (SequenceAverages.N0 T) := fun i x => ∑ ν : Fin 4, Dd d U ν (K ν i) x

/-- A single component of the signed divergence is the unit-spacing
source difference. -/
theorem vectorSignedDivergence_single (d : Bool) (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (κ : Fin 4) (J : Form1 N (SequenceAverages.N0 T)) :
    vectorSignedDivergence d T U (Pi.single κ J) = vectorSignedDiff d 1 U κ J := by
  classical
  rw [vectorSignedDiff_scale, inv_one, one_smul]
  funext i x
  simp only [vectorSignedDivergence, D1L_apply]
  rw [Finset.sum_eq_single κ]
  · rw [Pi.single_eq_same]
  · intro ν hν hne
    rw [Pi.single_eq_of_ne hne]
    cases d <;> simp [Dd, Dbw, Dfw, Ad]
  · exact False.elim ∘ (fun h => h (Finset.mem_univ _))

/-- The forward source stencil has a one-bond neighbourhood factor in the
small-field Hölder estimate. -/
noncomputable def signedSourceHolderCoefficient (d : Bool) (T : SeqDom) (ρ : ℝ) : ℝ :=
  if d then 2 * Ncb T * Real.exp (7 / 8 * ρ * (8 * (T.L : ℝ) ^ 2 + T.L + 4)) else 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4400000 in
-- Combine the two small-field source estimates in the same normalization.
private theorem clipped_source_signed_holder_raw (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ,
      ∀ T : SeqDom, T.L = L → m₀ ≤ T.mM → 21 * L ≤ T.R →
        ∀ (B : Fin 4 → Site (SequenceAverages.N0 T) → Mat) (α : ℝ)
          (D : Set (Site (SequenceAverages.N0 T))), (∀ z, T.ef z ∈ T.Ω 1 → z ∈ ΩDm T D) →
          RegFieldOn T D B α → 0 ≤ α → α ≤ a → (∀ μ x, B μ x ∈ G.lieC) →
          ∀ (u : Site (SequenceAverages.N0 T) → Matˣ), (∀ x, u x ∈ G.carrier) →
            let U' := (cfgX (truncD T D B)).gauge u
            let ρ := dsf1 T N
            let Cs := CsV T N (dsf0 T) α
              (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
            let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
              (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
            ∀ {y y' : Site (SequenceAverages.N0 T)}, y' ∈ detB T.toDomSeq →
              ∀ {K : Fin 4 → Form1 N (SequenceAverages.N0 T)} {Γ : ℝ}, 0 ≤ Γ →
              (∀ ν k x, (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x y' : ℝ) → K ν k x = 0) →
              (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) →
              ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (i : Fin 4)
              (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
              (∀ x, (T.L : ℝ) ^ T.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ) → ζ x = 0) →
              (∀ x, |ζ x| ≤ Zi) →
              (∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y →
                |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β) →
              holderNorm T.L T.k ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β
                (fun (_ : Unit) x => (ζ x : ℂ) •
                  P (vectorSignedDivergence d T U' (fun ν => AdF1 u (K ν))) i x) ≤
                SequenceAverages.a0 T ^ 2 *
                  (((T.L : ℝ) ^ T.k / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β *
                    ((Zβ + Zi) * (Kv T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) β *
                      (16 * (T.L : ℝ) ^ 3 * Cs)) * (T.L : ℝ) ^ T.toDomSeq.sc y *
                      Real.exp (-(7 / 8 * ρ * T.dF y y')) * (signedSourceHolderCoefficient d T ρ * Γ))) := by
  cases d
  · obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
      Gs_holder_sfG G hGc hG (NeZero.pos N) hconn L hL
    refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
    intro T hL' hm hR B α D hW hreg hα hαa hBc u hu
    dsimp only
    intro y y' hy K Γ hΓ hKs hKa β hβ₀ hβ₁ i ζ Zβ Zi hZβ hZi hs hb hMod
    have key := (@hGs T hL' hm hR B α D hW hreg hα hαa hBc u hu).2.1
      (y := y) (y' := y') hy (K := K) (Γ := Γ) hΓ hKs hKa (β := β) hβ₀ hβ₁ i ζ
      (Zβ := Zβ) (Zi := Zi) hZβ hZi hs hb hMod
    rw [zero_add] at key
    simp only [vectorSignedDivergence, Dd_false, signedSourceHolderCoefficient, Bool.false_eq_true, ite_false]
    exact key.trans_eq (by ring)
  · obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
      Gs_holder_fw_sfG G hGc hG (NeZero.pos N) hconn L hL
    refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
    intro T hL' hm hR B α D hW hreg hα hαa hBc u hu
    dsimp only
    intro y y' hy K Γ hΓ hKs hKa β hβ₀ hβ₁ i ζ Zβ Zi hZβ hZi hs hb hMod
    have key := @hGs T hL' hm hR B α D hW hreg hα hαa hBc u hu y y' hy K Γ hΓ hKs hKa
      β hβ₀ hβ₁ i ζ Zβ Zi hZβ hZi hs hb hMod
    simp only [vectorSignedDivergence, Dd_true, signedSourceHolderCoefficient, ite_true]
    exact key.trans_eq (by ring)


set_option maxRecDepth 4000 in
set_option maxHeartbeats 5200000 in
-- Apply the analytic source estimate to one component of the divergence.
private theorem pure_clipped_source_signed_holder (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' Koₜ Cₜ : ℝ,
      ∀ T : SeqDom, T.L = L → m₀ ≤ T.mM → 21 * L ≤ T.R →
        ∀ (B : Fin 4 → Site (SequenceAverages.N0 T) → Mat) (α : ℝ)
          (D : Set (Site (SequenceAverages.N0 T))), WideDom T D →
          RegFieldOn T D B α → 0 ≤ α → α ≤ a → (∀ μ x, B μ x ∈ G.lieC) →
          ∀ (u : Site (SequenceAverages.N0 T) → Matˣ), (∀ x, u x ∈ G.carrier) →
            let U' := (cfgX (truncD T D B)).gauge u
            let ρ := dsf1 T N
            let Cs := CsV T N (dsf0 T) α
              (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
            let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
              (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
              ∀ (y p : Bp T),
              ∀ (i ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)) (m : ℝ), 0 ≤ m →
              (∀ i x, aB T p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
              (∀ i x, ‖J i x‖ ≤ m) →
              ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (β Zβ Zi : ℝ), 0 < β → β < 1 →
                0 ≤ Zβ → 0 ≤ Zi →
                (∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) →
                (∀ x, |ζ x| ≤ Zi) →
                (∀ x x', Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 →
                  |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β) →
                holderNorm T.L (T.toDomSeq.sc y.1)
                  ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β
                  (fun (_ : Unit) x => (ζ x : ℂ) • P (vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U' ν J) i x) ≤
                    SequenceAverages.a0 T * (Zβ + Zi) *
                      (Kv T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) β *
                        (16 * (T.L : ℝ) ^ 3 * Cs) * signedSourceHolderCoefficient d T ρ) * aB T y *
                          Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1)) * (2 * m) := by
  obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
    clipped_source_signed_holder_raw d G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
  intro T hTl hm hTr B α D hW hreg hα' hαa hBc u huG
  dsimp only
  intro y p i κ J m hmJ hJ hJn ζ β Zβ Zi hβ₀ hβ₁ hZβ hZi hζ hζi hζb
  classical
  let U' := (cfgX (truncD T D B)).gauge u
  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
  let s := SequenceAverages.a0 T
  let ρ := dsf1 T N
  let Cs := CsV T N (dsf0 T) α
    (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
  let C := Kv T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) β *
    (16 * (T.L : ℝ) ^ 3 * Cs) * signedSourceHolderCoefficient d T ρ
  let E := Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1))
  let aY := aB T y
  let aK := (T.L : ℝ) ^ T.k
  let uInv : Site (SequenceAverages.N0 T) → Matˣ := fun x => (u x)⁻¹
  let K₀ : Fin 4 → Form1 N (SequenceAverages.N0 T) := Pi.single κ J
  let K := fun ν => AdF1 uInv (K₀ ν)
  have hK₂ : (fun ν => AdF1 u (K ν)) = K₀ := by
    funext ν
    exact AdF1_inv_cancel u (K₀ ν)
  have hKs (ν k : Fin 4) (x : Site (SequenceAverages.N0 T))
      (hx : (T.L : ℝ) ^ T.toDomSeq.sc p.1 ≤ (Blocks.dinf x p.1 : ℝ)) : K ν k x = 0 := by
    change Ad (uInv x) (K₀ ν k x) = 0
    by_cases hν : ν = κ
    · subst ν
      simp [K₀, hJ k x hx, Ad]
    · simp [K₀, Pi.single_eq_of_ne hν, Ad]
  have hKamp (ν : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      nsq (fun k => K ν k x) ≤ (2 * m) ^ 2 := by
    unfold nsq
    calc
      _ ≤ ∑ _k : Fin 4, m ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        change hs2 (Ad (uInv x) (K₀ ν k x)) ≤ _
        rw [← hs_sq, hs_Ad_unitary (SupportCont.unitary_inv (G.unitary _ (huG x)))]
        have hN : ‖K₀ ν k x‖ ≤ m := by
          by_cases hν : ν = κ
          · subst ν
            simpa [K₀] using hJn k x
          · simpa [K₀, Pi.single_eq_of_ne hν] using hmJ
        exact pow_le_pow_left₀ (hs_nonneg _) ((hs_le_opNorm (NeZero.pos N) _).trans hN) 2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have key := (@hGs T hTl hm hTr B α D hW.hwide hreg hα' hαa hBc u huG)
    (y := y.1) (y' := p.1) p.2 (K := K) (Γ := 2 * m) (by positivity) hKs hKamp
    (β := β) hβ₀ hβ₁ i ζ (Zβ := Zβ) (Zi := Zi) hZβ hZi
    (fun x hx => hζ x (by exact_mod_cast hx)) hζi (fun x x' hd => hζb x x' (by exact_mod_cast hd))
  rw [hK₂, show vectorSignedDivergence d T U' K₀ = vectorSignedDiff d 1 U' κ J from
    vectorSignedDivergence_single d T U' κ J] at key
  let W := (SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u
  let f (x : Site (SequenceAverages.N0 T)) := (ζ x : ℂ) • P (vectorSignedDiff d 1 U' κ J) i x
  have hKbd : holderNorm T.L T.k W β (fun (_ : Unit) x => f x) ≤
      s ^ 2 * ((aK / aY) ^ β * ((Zβ + Zi) * C * aY * E * (2 * m))) := by
    dsimp only [f, W, U', P]
    refine key.trans_eq ?_
    dsimp only [s, aK, aY, aB, C, E, Cs, ρ] <;> ring
  have haY := aB_pos T y
  have haK : 0 < aK := pow_pos (by exact_mod_cast T.Lpos) _
  have hc : aY / aK * (aK / aY) = 1 := by
    rw [div_mul_div_cancel₀ haK.ne', div_self haY.ne']
  have hCancel : (aY / aK) ^ β * (aK / aY) ^ β = 1 := by
    rw [← Real.mul_rpow (div_nonneg haY.le haK.le) (div_nonneg haK.le haY.le), hc, Real.one_rpow]
  have hSmall : holderNorm T.L (T.toDomSeq.sc y.1) W β (fun (_ : Unit) x => f x) ≤
      s ^ 2 * (Zβ + Zi) * C * aY * E * (2 * m) := by
    refine ((holderNorm_scale_le T.Lpos (T.toDomSeq.sc_le y.1) W hβ₀.le _).trans
      (mul_le_mul_of_nonneg_left hKbd (by positivity))).trans_eq ?_
    calc
      _ = ((aY / aK) ^ β * (aK / aY) ^ β) * (s ^ 2 * (Zβ + Zi) * C * aY * E * (2 * m)) := by
        change (aY / aK) ^ β * _ = _
        ring
      _ = _ := by rw [hCancel, one_mul]
  have hscale : vectorSignedDiff d (s : ℂ) U' κ J = (s : ℂ)⁻¹ • vectorSignedDiff d 1 U' κ J := by
    rw [vectorSignedDiff_scale d (s : ℂ), vectorSignedDiff_scale d 1, inv_one, one_smul]
  have hf : (fun (_ : Unit) x => (ζ x : ℂ) • P (vectorSignedDiff d (s : ℂ) U' κ J) i x) =
      fun (_ : Unit) x => (s : ℂ)⁻¹ • f x := by
    funext _ x
    rw [hscale, map_smul, Pi.smul_apply, Pi.smul_apply, smul_comm] <;> rfl
  rw [hf]
  refine ((holderNorm_const_smul_le W (T.toDomSeq.sc y.1) β (s : ℂ)⁻¹ f).trans
    (mul_le_mul_of_nonneg_left hSmall (norm_nonneg _))).trans_eq ?_
  have hS : 0 < s := SequenceAverages.a0_pos T
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le]
  change s⁻¹ * (s ^ 2 * (Zβ + Zi) * C * aY * E * (2 * m)) =
    s * (Zβ + Zi) * C * aY * E * (2 * m)
  field_simp [hS.ne'] <;> ring


set_option maxHeartbeats 6500000 in
-- Reconcile the source links in the compressed inverse before comparing transports.
/-- The cutoff Hölder bound for either signed source difference of the
actual clipped vector Green operator on a positive-scale block. -/
theorem clipped_cube_vector_signed_source_holder_of_agree (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              ∀ (y p : Bp T), 1 ≤ T.toDomSeq.sc y.1 →
              ∀ (i ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)) (m : ℝ), 0 ≤ m →
              (∀ i x, aB T p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
              (∀ i x, ‖J i x‖ ≤ m) →
              ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (β Zβ Zi F : ℝ), 0 < β → β < 1 →
                0 ≤ Zβ → 0 ≤ Zi →
                (∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) →
                (∀ x, |ζ x| ≤ Zi) →
                (∀ x x', Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 →
                  |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β) →
                (∀ x, ‖(ζ x : ℂ) • P (vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U ν J) i x‖ ≤ F) →
                holderNorm T.L (T.toDomSeq.sc y.1) U β
                  (fun (_ : Unit) x => (ζ x : ℂ) • P (vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U ν J) i x) ≤
                    SequenceAverages.a0 T * (Zβ + Zi) *
                      (Kv T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) β *
                        (16 * (T.L : ℝ) ^ 3 * Cs) * signedSourceHolderCoefficient d T ρ) * aB T y *
                          Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1)) * (2 * m) +
                    12 * T.L * α * F := by
  obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
    pure_clipped_source_signed_holder d G hGc hG hconn L hL
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨m₀, hm₀, min a (1 / (32 * (L : ℝ))), KoW, CW', Koₜ, Cₜ,
    lt_min ha (by positivity), ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let Uc : Config N (SequenceAverages.N0 T) := U
  obtain ⟨hW, B, u, huG, hBc, hreg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U V hUV hα₀ hα₁ hα hsmall
  let U' := (cfgX (truncD T D B)).gauge u
  have hUU (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) : Uc μ x = U' μ x := by
    change U μ x = U' μ x
    rw [hU μ x hx]
    exact congrArg (fun X : Mat => u x * expU (Complex.I • X) *
      (u (x + unit (SequenceAverages.N0 T) μ))⁻¹) (truncD_of_mem hx : truncD T D B μ x = B μ x).symm
  have hTl : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hR3 : 3 * T.L ≤ T.R := by omega
    exact_mod_cast hR3.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hRM' : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hL' : (0 : ℝ) ≤ T.L := by positivity
    linarith only [hRM, hL']
  have hα' : 0 ≤ α := by dsimp only [α]; positivity
  have hαa : α ≤ a := ha'.trans (min_le_left _ _)
  have hαL : 32 * (T.L : ℝ) * α ≤ 1 := by
    rw [hTl, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 32 * (L : ℝ))).mp (ha'.trans (min_le_right _ _))
  let ha₀ := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne'
  have hfr := GsD_frame hG T hRM' (hn_of_mM T (hm₀.trans hm)) hW hUU 1 ha₀
  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D ha₀
  dsimp only
  rw [hfr]
  intro y p hyPos i ν J m hmJ hJ hJn ζ β Zβ Zi F hβ₀ hβ₁ hZβ hZi hζ hζi hζb hF
  let s := SequenceAverages.a0 T
  let P₀ := piF1 hG D
  let A := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D ha₀
  have hComm : P (vectorSignedDiff d (s : ℂ) Uc ν J) = P (vectorSignedDiff d (s : ℂ) U' ν J) := by
    have he := piF1_signed_source_frame_eq hG hUU d (s : ℂ) ν J
    have hPi := piF1_idem hG D
    change cinv P₀ A (vectorSignedDiff d (s : ℂ) Uc ν J) =
      cinv P₀ A (vectorSignedDiff d (s : ℂ) U' ν J)
    exact (cinv_P hPi _).symm.trans ((congrArg (cinv P₀ A) he).trans (cinv_P hPi _))
  have hSmall := hGs T hTl hm hTr B α D hW hreg hα' hαa hBc u huG
    y p i ν J m hmJ hJ hJn ζ β Zβ Zi hβ₀ hβ₁ hZβ hZi hζ hζi hζb
  have hReg := regField_truncD (fun x hx => (hW.hwide x hx).1) hreg hα'
  let f (x : Site (SequenceAverages.N0 T)) := (ζ x : ℂ) • P (vectorSignedDiff d (s : ℂ) Uc ν J) i x
  have hf : f = fun x => (ζ x : ℂ) • P (vectorSignedDiff d (s : ℂ) U' ν J) i x := by
    funext x
    simp only [f, hComm]
  have hFrame := cutoff_holder_frame_positive hW hRM hReg hα' hαL Uc u
    (fun x => G.unitary _ (huG x)) hUU y hyPos hβ₀.le hβ₁.le f
    (fun x hx => by simp [f, hζ x hx]) hF
  refine hFrame.trans ?_
  rw [hf]
  exact add_le_add hSmall (le_refl _)

end WalkLocal
end CoreLean

