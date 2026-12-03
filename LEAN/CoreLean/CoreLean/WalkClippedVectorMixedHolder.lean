import CoreLean.WalkClippedVectorSourceHolder
import CoreLean.ModFromHolder
import CoreLean.HolderTransportsI

/-! Mixed derivative Hölder bounds on clipped vector Green operators. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SFBox.SeqDomBox CompressedInverse SequenceOperators VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The local coefficient for the sign of the output difference. -/
noncomputable def mixedOutputHolderCoefficient (b : Bool) (T : SeqDom) (α : ℝ) : ℝ :=
  if b then 1 else 2 + 8 * α * (T.L : ℝ) ^ 2

/-- The bound on the source modulus after choosing a signed source stencil. -/
noncomputable def mixedSourceHolderCoefficient (d : Bool) (T : SeqDom)
    (ρ α Γ M : ℝ) : ℝ :=
  if d then NW T * Real.exp (7 / 8 * ρ * (16 * (T.L : ℝ) ^ 2 + T.L)) * (Lw T α Γ M + 2 * Γ)
  else M + Γ

set_option maxRecDepth 4400 in
set_option maxHeartbeats 8000000 in
private theorem clipped_mixed_signed_holder_raw (b d : Bool)
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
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
              ∀ {K : Fin 4 → Form1 N (SequenceAverages.N0 T)} {Γ M : ℝ}, 0 ≤ Γ → 0 ≤ M →
              (∀ ν k x, (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x y' : ℝ) → K ν k x = 0) →
              (∀ ν x, nsq (fun k => K ν k x) ≤ Γ ^ 2) →
              ∀ {β : ℝ}, 0 < β → β < 1 →
              (∀ ν k x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y' →
                hs (K ν k x - K ν k x') ≤ M * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y') ^ β) →
              ∀ (i κ : Fin 4) (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
              (∀ x, (T.L : ℝ) ^ T.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ) → ζ x = 0) →
              (∀ x, |ζ x| ≤ Zi) →
              (∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y →
                |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β) →
              holderNorm T.L T.k ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β
                (fun (_ : Unit) x => (ζ x : ℂ) • signedDiff b (SequenceAverages.a0 T : ℂ) U' κ
                  (P (vectorSignedDivergence d T U' (fun ν => AdF1 u (K ν))) i) x) ≤
                SequenceAverages.a0 T * (((T.L : ℝ) ^ T.k / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β *
                  ((Zβ + Zi) * (mixedOutputHolderCoefficient b T α *
                    (Real.sqrt N * K2g T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β)) *
                    Real.exp (-(7 / 8 * ρ * T.dF y y')) *
                    mixedSourceHolderCoefficient d T ρ α Γ M)) := by
  cases b <;> cases d
  · obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
      Gs_holder_second_bw_sfG G hGc hG (NeZero.pos N) hconn L hL
    refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
    intro T hTl hm hTr B α D hW hreg hα hαa hBc u hu
    dsimp only
    intro y y' hy K Γ M hΓ hM hKs hKa β hβ₀ hβ₁ hKβ i κ ζ Zβ Zi hZβ hZi hζ hζi hζb
    have key := (@hGs T hTl hm hTr B α D hW hreg hα hαa hBc u hu)
      (y := y) (y' := y') hy (K := K) (Γ := Γ) (Λm := M) hΓ hM hKs hKa
      (β := β) hβ₀ hβ₁ hKβ i κ ζ (Zβ := Zβ) (Zi := Zi) hZβ hZi hζ hζi hζb
    rw [zero_add] at key
    simp only [signedDiff, vectorSignedDivergence, Dd_false, mixedOutputHolderCoefficient,
      mixedSourceHolderCoefficient, Bool.false_eq_true, ite_false]
    exact key.trans_eq (by ring)
  · obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
      Gs_holder_second_bwfw_sfG G hGc hG (NeZero.pos N) hconn L hL
    refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
    intro T hTl hm hTr B α D hW hreg hα hαa hBc u hu
    dsimp only
    intro y y' hy K Γ M hΓ hM hKs hKa β hβ₀ hβ₁ hKβ i κ ζ Zβ Zi hZβ hZi hζ hζi hζb
    have key := (@hGs T hTl hm hTr B α D hW hreg hα hαa hBc u hu)
      (y := y) (y' := y') hy (K := K) (Γ := Γ) (Λm := M) hΓ hM hKs hKa
      (β := β) hβ₀ hβ₁ hKβ i κ ζ (Zβ := Zβ) (Zi := Zi) hZβ hZi hζ hζi hζb
    simp only [signedDiff, vectorSignedDivergence, Dd_true, mixedOutputHolderCoefficient,
      mixedSourceHolderCoefficient, Bool.false_eq_true, ite_false, ite_true]
    exact key.trans_eq (by ring)
  · obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
      Gs_holder_sfG G hGc hG (NeZero.pos N) hconn L hL
    refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
    intro T hTl hm hTr B α D hW hreg hα hαa hBc u hu
    dsimp only
    intro y y' hy K Γ M hΓ hM hKs hKa β hβ₀ hβ₁ hKβ i κ ζ Zβ Zi hZβ hZi hζ hζi hζb
    have key := (@hGs T hTl hm hTr B α D hW hreg hα hαa hBc u hu).2.2
      (y := y) (y' := y') hy (K := K) (Γ := Γ) (Λm := M) hΓ hM hKs hKa
      (β := β) hβ₀ hβ₁ hKβ i κ ζ (Zβ := Zβ) (Zi := Zi) hZβ hZi hζ hζi hζb
    rw [zero_add] at key
    simp only [signedDiff, vectorSignedDivergence, Dd_false, mixedOutputHolderCoefficient,
      mixedSourceHolderCoefficient, Bool.false_eq_true, ite_false, ite_true]
    exact key.trans_eq (by ring)
  · obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
      Gs_holder_second_fw_sfG G hGc hG (NeZero.pos N) hconn L hL
    refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
    intro T hTl hm hTr B α D hW hreg hα hαa hBc u hu
    dsimp only
    intro y y' hy K Γ M hΓ hM hKs hKa β hβ₀ hβ₁ hKβ i κ ζ Zβ Zi hZβ hZi hζ hζi hζb
    have key := (@hGs T hTl hm hTr B α D hW hreg hα hαa hBc u hu)
      (y := y) (y' := y') hy (K := K) (Γ := Γ) (Λm := M) hΓ hM hKs hKa
      (β := β) hβ₀ hβ₁ hKβ i κ ζ (Zβ := Zβ) (Zi := Zi) hZβ hZi hζ hζi hζb
    simp only [signedDiff, vectorSignedDivergence, Dd_true, mixedOutputHolderCoefficient,
      mixedSourceHolderCoefficient, ite_true]
    exact key.trans_eq (by ring)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6500000 in
/-- Local signed mixed differences with Hölder input in the
unitary frame. The two physical difference scales cancel. -/
theorem pure_clipped_vector_mixed_holder (b d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              ∀ (i κ ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)) (m M : ℝ), 0 ≤ m → 0 ≤ M →
              (∀ i x, aB T p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
              (∀ i x, ‖J i x‖ ≤ m) →
              ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (β Zβ Zi : ℝ), 0 < β → β < 1 →
                0 ≤ Zβ → 0 ≤ Zi →
                (∀ i x x', Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc p.1 →
                  hs (Ad (u x)⁻¹ (J i x) - Ad (u x')⁻¹ (J i x')) ≤
                    M * ((Blocks.d1 x x' : ℝ) / aB T p) ^ β) →
                (∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) →
                (∀ x, |ζ x| ≤ Zi) →
                (∀ x x', Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 →
                  |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β) →
                holderNorm T.L (T.toDomSeq.sc y.1)
                  ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β
                  (fun (_ : Unit) x => (ζ x : ℂ) • signedDiff b (SequenceAverages.a0 T : ℂ) U'
                    κ (P (vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U' ν J) i) x) ≤
                    mixedOutputHolderCoefficient b T α * (Zβ + Zi) *
                      (Real.sqrt N * K2g T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β) *
                      Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1)) * (mixedSourceHolderCoefficient d T ρ α (2 * m) M) := by
  obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
    clipped_mixed_signed_holder_raw b d G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
  intro T hTl hm hTr B α D hW hreg hα' hαa hBc u huG
  dsimp only
  intro y p i κ ν J m M hmJ hM hJ hJn ζ β Zβ Zi hβ₀ hβ₁ hZβ hZi hJmod hζ hζi hζb
  classical
  let U' := (cfgX (truncD T D B)).gauge u
  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
  let s := SequenceAverages.a0 T
  let ρ := dsf1 T N
  let Cs := CsV T N (dsf0 T) α
    (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
  let C := mixedOutputHolderCoefficient b T α *
    (Real.sqrt N * K2g T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β)
  let E := Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1))
  let aY := aB T y
  let aK := (T.L : ℝ) ^ T.k
  let uInv : Site (SequenceAverages.N0 T) → Matˣ := fun x => (u x)⁻¹
  let K₀ : Fin 4 → Form1 N (SequenceAverages.N0 T) := Pi.single ν J
  let K := fun ν => AdF1 uInv (K₀ ν)
  have hK₂ : (fun ν => AdF1 u (K ν)) = K₀ := by
    funext ν
    exact AdF1_inv_cancel u (K₀ ν)
  have hKs (μ k : Fin 4) (x : Site (SequenceAverages.N0 T))
      (hx : (T.L : ℝ) ^ T.toDomSeq.sc p.1 ≤ (Blocks.dinf x p.1 : ℝ)) : K μ k x = 0 := by
    change Ad (uInv x) (K₀ μ k x) = 0
    by_cases hμ : μ = ν
    · subst μ
      simp [K₀, hJ k x hx, Ad]
    · simp [K₀, Pi.single_eq_of_ne hμ, Ad]
  have hKamp (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      nsq (fun k => K μ k x) ≤ (2 * m) ^ 2 := by
    unfold nsq
    calc
      _ ≤ ∑ _k : Fin 4, m ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        change hs2 (Ad (uInv x) (K₀ μ k x)) ≤ _
        rw [← hs_sq, hs_Ad_unitary (SupportCont.unitary_inv (G.unitary _ (huG x)))]
        have hN : ‖K₀ μ k x‖ ≤ m := by
          by_cases hμ : μ = ν
          · subst μ
            simpa [K₀] using hJn k x
          · simpa [K₀, Pi.single_eq_of_ne hμ] using hmJ
        exact pow_le_pow_left₀ (hs_nonneg _) ((hs_le_opNorm (NeZero.pos N) _).trans hN) 2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hMod (μ k : Fin 4) (x x' : Site (SequenceAverages.N0 T))
      (hx : (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc p.1) :
      hs (K μ k x - K μ k x') ≤
        M * ((Blocks.d1 x x' : ℝ) / aB T p) ^ β := by
    by_cases hμ : μ = ν
    · subst μ
      have h := hJmod k x x' (by exact_mod_cast hx)
      change hs (Ad (u x)⁻¹ (K₀ ν k x) - Ad (u x')⁻¹ (K₀ ν k x')) ≤ _
      simp only [K₀, Pi.single_eq_same]
      exact h
    · have hKzero (x : Site (SequenceAverages.N0 T)) : K μ k x = 0 := by
        simp [K, K₀, Pi.single_eq_of_ne hμ, AdF1, Ad]
      rw [hKzero, hKzero, sub_zero]
      rw [show hs (0 : Mat) = 0 by simp [hs, hs2, ntr]]
      exact mul_nonneg hM (Real.rpow_nonneg
        (div_nonneg (by positivity) (aB_pos T p).le) _)
  have key := (@hGs T hTl hm hTr B α D hW.hwide hreg hα' hαa hBc u huG)
    (y := y.1) (y' := p.1) p.2 (K := K) (Γ := 2 * m) (M := M) (by positivity) hM hKs hKamp
    (β := β) hβ₀ hβ₁ hMod i κ ζ (Zβ := Zβ) (Zi := Zi) hZβ hZi
    (fun x hx => hζ x (by exact_mod_cast hx)) hζi (fun x x' hd => hζb x x' (by exact_mod_cast hd))
  rw [hK₂, vectorSignedDivergence_single d T U' ν J] at key
  let W := (SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u
  let f (x : Site (SequenceAverages.N0 T)) :=
    (ζ x : ℂ) • signedDiff b (s : ℂ) U' κ (P (vectorSignedDiff d 1 U' ν J) i) x
  have hKbd : holderNorm T.L T.k W β (fun (_ : Unit) x => f x) ≤
      s * ((aK / aY) ^ β * ((Zβ + Zi) * C * E * (mixedSourceHolderCoefficient d T ρ α (2 * m) M))) := by
    change holderNorm T.L T.k W β (fun (_ : Unit) x => f x) ≤ _ at key
    refine key.trans_eq ?_
    dsimp only [s, aK, aY, aB, C, E, Cs, ρ] <;> ring
  have haY := aB_pos T y
  have haK : 0 < aK := pow_pos (by exact_mod_cast T.Lpos) _
  have hc : aY / aK * (aK / aY) = 1 := by
    rw [div_mul_div_cancel₀ haK.ne', div_self haY.ne']
  have hCancel : (aY / aK) ^ β * (aK / aY) ^ β = 1 := by
    rw [← Real.mul_rpow (div_nonneg haY.le haK.le) (div_nonneg haK.le haY.le), hc, Real.one_rpow]
  have hSmall : holderNorm T.L (T.toDomSeq.sc y.1) W β (fun (_ : Unit) x => f x) ≤
      s * (Zβ + Zi) * C * E * (mixedSourceHolderCoefficient d T ρ α (2 * m) M) := by
    refine ((holderNorm_scale_le T.Lpos (T.toDomSeq.sc_le y.1) W hβ₀.le _).trans
      (mul_le_mul_of_nonneg_left hKbd (by positivity))).trans_eq ?_
    calc
      _ = ((aY / aK) ^ β * (aK / aY) ^ β) * (s * (Zβ + Zi) * C * E * (mixedSourceHolderCoefficient d T ρ α (2 * m) M)) := by
        change (aY / aK) ^ β * _ = _
        ring
      _ = _ := by rw [hCancel, one_mul]
  have hscale : vectorSignedDiff d (s : ℂ) U' ν J = (s : ℂ)⁻¹ • vectorSignedDiff d 1 U' ν J := by
    rw [vectorSignedDiff_scale d (s : ℂ), vectorSignedDiff_scale d 1, inv_one, one_smul]
  have hf : (fun (_ : Unit) x => (ζ x : ℂ) • signedDiff b (s : ℂ) U' κ
      (P (vectorSignedDiff d (s : ℂ) U' ν J) i) x) =
      fun (_ : Unit) x => (s : ℂ)⁻¹ • f x := by
    funext _ x
    rw [hscale, map_smul, Pi.smul_apply]
    dsimp only [f]
    cases b <;> simp only [signedDiff, Bool.false_eq_true, ite_false, ite_true, Dbw, Dfw, Pi.smul_apply,
      Ad_smul, ← smul_sub] <;> rw [smul_comm (ζ x : ℂ) (s : ℂ)⁻¹]
  rw [hf]
  refine ((holderNorm_const_smul_le W (T.toDomSeq.sc y.1) β (s : ℂ)⁻¹ f).trans
    (mul_le_mul_of_nonneg_left hSmall (norm_nonneg _))).trans_eq ?_
  have hS : 0 < s := SequenceAverages.a0_pos T
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le]
  have he : s⁻¹ * (s * (Zβ + Zi) * C * E * (mixedSourceHolderCoefficient d T ρ α (2 * m) M)) =
      C * (Zβ + Zi) * E * (mixedSourceHolderCoefficient d T ρ α (2 * m) M) := by
    calc
      _ = (s⁻¹ * s) * (C * (Zβ + Zi) * E * (mixedSourceHolderCoefficient d T ρ α (2 * m) M)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hS.ne', one_mul]
  rw [he]
  dsimp only [C, E, ρ, Cs]
  ring


set_option maxHeartbeats 2500000 in
/-- A positive-scale source has a Hölder modulus in the local unitary
frame, with the regular-field transport correction. -/
theorem clipped_source_modulus_from_holder {S : SeqDom} {D : Set (Site (SequenceAverages.N0 S))} (hW : WideDom S D)
    (hRM : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {X : Fin 4 → (Site (SequenceAverages.N0 S)) → Mat} {α : ℝ} (hX : RegField S X α)
    (hα₀ : 0 ≤ α) (hα : 32 * S.L * α ≤ 1)
    (U : Config N (SequenceAverages.N0 S)) (u : (Site (SequenceAverages.N0 S)) → Matˣ)
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUV : ∀ μ x, x ∈ nearD S D → U μ x = ((cfgX X).gauge u) μ x)
    (y : Bp S) (hPos : 1 ≤ S.toDomSeq.sc y.1) {β F : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (f : (Site (SequenceAverages.N0 S)) → Mat)
    (hsupp : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → f x = 0)
    (hF : ∀ x, ‖f x‖ ≤ F) {B : ℝ}
    (hB : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => f x) ≤ B)
    (x x' : Site (SequenceAverages.N0 S)) (hxx : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) :
    hs (Ad (u x)⁻¹ (f x) - Ad (u x')⁻¹ (f x')) ≤
      (B + 12 * S.L * α * F) * ((Blocks.d1 x x' : ℝ) / aB S y) ^ β := by
  have hPairs (v v' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S)))
      (_ : v ≠ v') (hd : Blocks.d1 v v' ≤ S.L ^ S.toDomSeq.sc y.1)
      (hγ : IsShortest v v' γ) (hNZ : f v' ≠ 0) :
      (∀ bond ∈ γ, U.val bond = ((cfgX X).gauge u).val bond) ∧
        ∃ z, S.ef z ∈ S.Ω (S.toDomSeq.sc y.1) ∧ Blocks.dinf v' z ≤ S.L ^ S.toDomSeq.sc y.1 := by
    have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have hL : (0 : ℝ) ≤ S.L := by positivity
      linarith only [hRM, hL]
    have hy : S.ef y.1 ∈ S.Ω (S.toDomSeq.sc y.1) :=
      S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff _ _).2 le_rfl)
    have hv' : Blocks.dinf v' y.1 < S.L ^ S.toDomSeq.sc y.1 :=
      lt_of_not_ge (fun h => hNZ (hsupp v' h))
    refine ⟨?_, y.1, hy, hv'.le⟩
    intro b hb
    have ht := between_of_shortest hγ b hb
    have hnear (z : (Site (SequenceAverages.N0 S))) (h : Blocks.d1 v z + Blocks.d1 z v' = Blocks.d1 v v') : z ∈ nearD S D := by
      apply mem_nearD_of_mem
      apply positive_scale_holder_sites_retained hW hRM' y hPos
      have h₁ := Blocks.dinf_triangle z v' y.1
      have h₂ := Blocks.dinf_le_d1 z v'
      omega
    have hs := hnear b.site ht.1
    have he := hnear b.plus ht.2
    rcases b with ⟨z, ν, d⟩
    cases d
    · change z - unit _ ν ∈ nearD S D at he
      simp only [Config.val, Bool.false_eq_true, ite_false, hUV ν _ he]
    · change z ∈ nearD S D at hs
      simp only [Config.val, ite_true, hUV ν _ hs]
  have hf := (holderNorm_cmp_end2 S hX hα₀ hα hRM (S.toDomSeq.sc_le y.1) U u hu
    hβ₀ hβ₁ f hF hPairs).trans (add_le_add hB (le_refl _))
  exact mod_of_holder (NeZero.pos N) u hu f hf x x' hxx

set_option maxHeartbeats 1300000 in
/-- For a field supported in an enlarged block, a shortest path to the
zero set bounds its pointwise norm by its cutoff Hölder seminorm. -/
theorem holderNorm_dominates_sup_on_block {T : SeqDom} (y : Bp T)
    (U : Config N (SequenceAverages.N0 T)) {β : ℝ} (hβ : 0 ≤ β)
    (hSize : 2 * T.L ^ T.toDomSeq.sc y.1 < SequenceAverages.N0 T)
    (f : Site (SequenceAverages.N0 T) → Mat)
    (hsupp : ∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → f x = 0) (x : Site (SequenceAverages.N0 T)) :
    ‖f x‖ ≤ holderNorm T.L (T.toDomSeq.sc y.1) U β (fun (_ : Unit) x => f x) := by
  by_cases hx : Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1
  · have hL : 1 ≤ T.L := T.Lpos
    obtain ⟨z, hz, hzx, hne⟩ := Transports.exists_out (one_le_pow₀ hL) hSize x y.1 hx
    obtain ⟨γ, hγ⟩ := Transports.exists_shortest x z
    have hDist : Blocks.d1 x z ≤ T.L ^ T.toDomSeq.sc y.1 := by rwa [Transports.d1_comm]
    have h := norm_sub_le_holderNorm (U := U) (β := β) (f := fun (_ : Unit) => f)
      T.Lpos () hne.symm hDist hγ
    have hw : ((Blocks.d1 x z : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β ≤ 1 := by
      apply Real.rpow_le_one (by positivity) _ hβ
      rw [div_le_one (pow_pos (by exact_mod_cast T.Lpos) _)]
      exact_mod_cast hDist
    rw [hsupp z hz, show Ad (U.hol γ) 0 = 0 by simp [Ad], zero_sub, norm_neg] at h
    exact h.trans (mul_le_of_le_one_left holderNorm_nonneg hw)
  · rw [hsupp x (le_of_not_gt hx), norm_zero]
    exact holderNorm_nonneg

set_option maxRecDepth 4200 in
set_option maxHeartbeats 7800000 in
/-- The signed mixed Hölder estimate on an actual clipped cube at
positive source and output scales. -/
theorem clipped_cube_vector_mixed_holder_of_agree (b d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              ∀ (y p : Bp T), 2 * T.L ^ T.toDomSeq.sc y.1 < SequenceAverages.N0 T →
              ∀ (i κ ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)) (m B : ℝ), 0 ≤ m → 0 ≤ B →
              (∀ i x, aB T p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
              (∀ i x, ‖J i x‖ ≤ m) →
              ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (β Zβ Zi : ℝ), 0 < β → β < 1 →
                0 ≤ Zβ → 0 ≤ Zi →
                (∀ k, holderNorm T.L (T.toDomSeq.sc p.1) U β
                  (fun (_ : Unit) x => J k x) ≤ B) →
                (∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) →
                (∀ x, |ζ x| ≤ Zi) →
                (∀ x x', Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 →
                  |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β) →
                let a := SequenceAverages.a0 T
                let f (x : Site (SequenceAverages.N0 T)) :=
                  (ζ x : ℂ) • vectorSignedDiff b (a : ℂ) U κ (P (vectorSignedDiff d (a : ℂ) U ν J)) i x
                let Q := mixedOutputHolderCoefficient b T α * (Zβ + Zi) *
                  (Real.sqrt N * K2g T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β) *
                  Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1)) *
                  mixedSourceHolderCoefficient d T ρ α (2 * m) (B + 12 * T.L * α * m + 2 * m)
                (1 ≤ T.toDomSeq.sc y.1 →
                  holderNorm T.L (T.toDomSeq.sc y.1) U β (fun (_ : Unit) x => f x) ≤ 2 * Q) ∧
                  ∀ x, ‖f x‖ ≤ 2 * Q := by
  obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
    pure_clipped_vector_mixed_holder b d G hGc hG hconn L hL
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
  intro y p hSize i κ ν J m B₀ hmJ hB₀ hJ hJn ζ β Zβ Zi hβ₀ hβ₁ hZβ hZi hJH hζ hζi hζb
  let s := SequenceAverages.a0 T
  let P₀ := piF1 hG D
  let A := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D ha₀
  have hComm : P (vectorSignedDiff d (s : ℂ) Uc ν J) = P (vectorSignedDiff d (s : ℂ) U' ν J) := by
    have he := piF1_signed_source_frame_eq hG hUU d (s : ℂ) ν J
    have hPi := piF1_idem hG D
    change cinv P₀ A (vectorSignedDiff d (s : ℂ) Uc ν J) =
      cinv P₀ A (vectorSignedDiff d (s : ℂ) U' ν J)
    exact (cinv_P hPi _).symm.trans ((congrArg (cinv P₀ A) he).trans (cinv_P hPi _))
  have hReg := regField_truncD (fun x hx => (hW.hwide x hx).1) hreg hα'
  have hu (x : Site (SequenceAverages.N0 T)) : (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (huG x)
  let B₁ := B₀ + 12 * T.L * α * m + 2 * m
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hJmod (k : Fin 4) (x x' : Site (SequenceAverages.N0 T))
      (hx : Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc p.1) :
      hs (Ad (u x)⁻¹ (J k x) - Ad (u x')⁻¹ (J k x')) ≤
        B₁ * ((Blocks.d1 x x' : ℝ) / aB T p) ^ β := by
    have hR₀ := Real.rpow_nonneg
      (div_nonneg (by positivity : 0 ≤ (Blocks.d1 x x' : ℝ)) (aB_pos T p).le) β
    by_cases hpPos : 1 ≤ T.toDomSeq.sc p.1
    · have he := clipped_source_modulus_from_holder hW hRM hReg hα' hαL Uc u hu hUU
        p hpPos hβ₀.le hβ₁.le (J k)
        (fun x hx => hJ k x (by dsimp only [aB]; exact_mod_cast hx))
        (hJn k) (hJH k) x x' hx
      exact he.trans (mul_le_mul_of_nonneg_right (by dsimp only [B₁]; linarith only [hmJ]) hR₀)
    · have hn : T.toDomSeq.sc p.1 = 0 := by omega
      by_cases hxx : x = x'
      · subst x'
        rw [sub_self, RegularAverages.hs_zero']
        exact mul_nonneg hB₁ hR₀
      have hd : Blocks.d1 x x' = 1 := by
        have hpos := Transports.d1_pos hxx
        rw [hn, pow_zero] at hx
        omega
      have hPow : ((Blocks.d1 x x' : ℝ) / aB T p) ^ β = 1 := by
        simp only [hd, Nat.cast_one, aB, hn, pow_zero, div_one, Real.one_rpow]
      rw [hPow, mul_one]
      refine (hs_le_opNorm (NeZero.pos N) _).trans ((norm_sub_le _ _).trans ?_)
      rw [SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem (huG x)),
        SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem (huG x'))]
      have he := add_le_add (hJn k x) (hJn k x')
      have hRest : 0 ≤ B₀ + 12 * T.L * α * m := by positivity
      dsimp only [B₁]
      linarith only [he, hRest]
  have hSmall := hGs T hTl hm hTr B α D hW hreg hα' hαa hBc u huG
    y p i κ ν J m B₁ hmJ hB₁ hJ hJn ζ β Zβ Zi hβ₀ hβ₁ hZβ hZi hJmod hζ hζi hζb
  let v := P (vectorSignedDiff d (s : ℂ) U' ν J)
  let f (x : Site (SequenceAverages.N0 T)) := (ζ x : ℂ) • vectorSignedDiff b (s : ℂ) Uc κ (P (vectorSignedDiff d (s : ℂ) Uc ν J)) i x
  let ρ := dsf1 T N
  let Cs := CsV T N (dsf0 T) α
    (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
  let Q := mixedOutputHolderCoefficient b T α * (Zβ + Zi) *
    (Real.sqrt N * K2g T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β) *
    Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1)) *
    mixedSourceHolderCoefficient d T ρ α (2 * m) B₁
  change (1 ≤ T.toDomSeq.sc y.1 →
      holderNorm T.L (T.toDomSeq.sc y.1) Uc β (fun (_ : Unit) x => f x) ≤ 2 * Q) ∧
      ∀ x, ‖f x‖ ≤ 2 * Q
  let W := (SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u
  let w (x : Site (SequenceAverages.N0 T)) := (ζ x : ℂ) • vectorSignedDiff b (s : ℂ) U' κ v i x
  have hSmall' : holderNorm T.L (T.toDomSeq.sc y.1) W β (fun (_ : Unit) x => w x) ≤ Q := by
    simpa only [w, v, W, vectorSignedDiff_apply] using hSmall
  have hv (k : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∉ D) : v k x = 0 :=
    GsD_out hG T U' 1 D ha₀ _ k hx
  have hfv (x : Site (SequenceAverages.N0 T)) :
      f x = (ζ x : ℂ) • vectorSignedDiff b (s : ℂ) Uc κ v i x :=
    congrArg (fun w : Form1 N (SequenceAverages.N0 T) =>
      (ζ x : ℂ) • vectorSignedDiff b (s : ℂ) Uc κ w i x) hComm
  have hForm (x : Site (SequenceAverages.N0 T)) : f x = w x := by
    rw [hfv]
    dsimp only [w]
    simp only [vectorSignedDiff_apply]
    exact congrArg (fun M : Mat => (ζ x : ℂ) • M)
      (congrFun (signedDiff_frame_eq b (s : ℂ) κ hUU (v i) (hv i)) x)
  have hF (x : Site (SequenceAverages.N0 T)) : ‖f x‖ ≤ Q := by
    rw [hForm x]
    exact (holderNorm_dominates_sup_on_block y W hβ₀.le hSize w
      (fun x hx => by simp [w, hζ x hx]) x).trans hSmall'
  have hQ₀ : 0 ≤ Q := (norm_nonneg _).trans (hF 0)
  refine ⟨?_, fun x => (hF x).trans (by linarith only [hQ₀])⟩
  intro hyPos
  have hFrame := signed_gradient_cutoff_holder_frame_positive hW hRM hReg hα' hαL Uc u
    hu hUU v hv (s : ℂ) b κ i y hyPos (F := Q) hβ₀.le hβ₁.le ζ hζ (fun x => by
      rw [← hfv x]
      exact hF x)
  have he : (fun (_ : Unit) x => f x) = fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff b (s : ℂ) Uc κ v i x :=
    funext fun _ => funext hfv
  rw [he]
  have hHalf : 12 * (T.L : ℝ) * α ≤ 1 / 2 := by linarith only [hαL]
  refine (hFrame.trans (add_le_add hSmall' (le_refl _))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hHalf hQ₀, hQ₀]

end WalkLocal
end CoreLean
