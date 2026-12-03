import CoreLean.WalkVectorDirichletHolderFrame

/-! The clipped small-field estimate for a cutoff signed gradient. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SFBox.SeqDomBox CompressedInverse SequenceOperators VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The small-field gradient coefficient for the specified stencil orientation. -/
noncomputable def signedSmallFieldHolderCoeff (d : Bool) (T : SeqDom) (N : ℕ)
    (ρ Cs CN α β : ℝ) : ℝ :=
  if d then Kh T N ρ Cs CN α β else Khb T N ρ Cs CN α β

set_option maxRecDepth 3800 in
set_option maxHeartbeats 5300000 in
-- Select the existing small-field estimate before transporting the cutoff.
private theorem clipped_vector_signed_holder_raw (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              ∀ {J : Form1 N (SequenceAverages.N0 T)} {F : ℝ}, 0 ≤ F →
              (∀ k x, (T.L : ℝ) ^ T.toDomSeq.sc y' ≤ (Blocks.dinf x y' : ℝ) → J k x = 0) →
              (∀ x, nsq (fun k => J k x) ≤ F ^ 2) →
              ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k₀ ν : Fin 4)
              (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
              (∀ x, (T.L : ℝ) ^ T.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ) → ζ x = 0) →
              (∀ x, |ζ x| ≤ Zi) →
              (∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y →
                |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β) →
              holderNorm T.L T.k ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β
                (fun (_ : Unit) x => (ζ x : ℂ) • signedDiff d (SequenceAverages.a0 T : ℂ)
                  U' ν ((P (AdF1 u J + DsUc U' 0)) k₀) x) ≤
                SequenceAverages.a0 T *
                  (((T.L : ℝ) ^ T.k / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β *
                    ((Zβ + Zi) *
                      (signedSmallFieldHolderCoeff d T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β *
                        (16 * (T.L : ℝ) ^ 4 * Cs) * (T.L : ℝ) ^ T.toDomSeq.sc y *
                          Real.exp (-(7 / 8 * ρ * T.dF y y')) * F))) := by
  cases d
  · obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
      Gs_holder_Dbw_sfG G hGc hG (NeZero.pos N) hconn L hL
    refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
    intro T hL' hm hR B α D hW hreg hα hαa hBc u hu
    dsimp only
    intro y y' hy J F hF hJs hJa β hβ₀ hβ₁ k ν ζ Zβ Zi hZβ hZi hs hb hMod
    simp only [signedDiff, signedSmallFieldHolderCoeff, Bool.false_eq_true, ite_false]
    have key := @hGs T hL' hm hR B α D hW hreg hα hαa hBc u hu y y' hy J F hF hJs hJa
      β hβ₀ hβ₁ k ν ζ Zβ Zi hZβ hZi hs hb hMod
    exact key.trans_eq (by ring)
  · obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
      Gs_holder_sfG G hGc hG (NeZero.pos N) hconn L hL
    refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
    intro T hL' hm hR B α D hW hreg hα hαa hBc u hu
    dsimp only
    intro y y' hy J F hF hJs hJa β hβ₀ hβ₁ k ν ζ Zβ Zi hZβ hZi hs hb hMod
    simp only [signedDiff, signedSmallFieldHolderCoeff, ite_true]
    have key := (@hGs T hL' hm hR B α D hW hreg hα hαa hBc u hu).1
      (y := y) (y' := y') hy (J := J) (F := F) hF hJs hJa (β := β) hβ₀ hβ₁ k ν ζ
      (Zβ := Zβ) (Zi := Zi) hZβ hZi hs hb hMod
    exact key.trans_eq (by ring)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 4300000 in
-- Specialize the small-field estimate before substituting the local sequence.
private theorem pure_clipped_vector_signed_holder (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 T))) J →
              (∀ i x, ‖J i x‖ ≤ m) →
              ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (β Zβ Zi : ℝ), 0 < β → β < 1 →
                0 ≤ Zβ → 0 ≤ Zi →
                (∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) →
                (∀ x, |ζ x| ≤ Zi) →
                (∀ x x', Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 →
                  |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β) →
                holderNorm T.L (T.toDomSeq.sc y.1)
                  ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β
                  (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U' ν (P J) i x) ≤
                    SequenceAverages.a0 T * (Zβ + Zi) *
                      (signedSmallFieldHolderCoeff d T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β *
                        (16 * (T.L : ℝ) ^ 4 * Cs)) * aB T y *
                          Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1)) * (2 * m) := by
  obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
    clipped_vector_signed_holder_raw d G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, ?_⟩
  intro T hTl hm hTr B α D hW hreg hα' hαa hBc u huG
  dsimp only
  intro y p i ν J m hmJ hJ hJn ζ β Zβ Zi hβ₀ hβ₁ hZβ hZi hζ hζi hζb
  let U' := (cfgX (truncD T D B)).gauge u
  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
  let s := SequenceAverages.a0 T
  let ρ := dsf1 T N
  let Cs := CsV T N (dsf0 T) α
    (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
  let K := signedSmallFieldHolderCoeff d T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β * (16 * (T.L : ℝ) ^ 4 * Cs)
  let E := Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1))
  let aY := aB T y
  let aK := (T.L : ℝ) ^ T.k
  let uInv : Site (SequenceAverages.N0 T) → Matˣ := fun x => (u x)⁻¹
  have hJ₂ : AdF1 (n := SequenceAverages.N0 T) u (AdF1 uInv J) = J := AdF1_inv_cancel u J
  have hJs (k : Fin 4) (x : Site (SequenceAverages.N0 T))
      (hx : (T.L : ℝ) ^ T.toDomSeq.sc p.1 ≤ (Blocks.dinf x p.1 : ℝ)) : AdF1 uInv J k x = 0 := by
    change Ad (uInv x) (J k x) = 0
    have hOut : x ∉ Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1 := fun h => (dinf_lt_of_blk T h).not_ge hx
    rw [hJ k x hOut]
    simp [Ad]
  have hJamp (x : Site (SequenceAverages.N0 T)) :
      nsq (fun k => AdF1 uInv J k x) ≤ (2 * m) ^ 2 := by
    unfold nsq
    calc
      _ ≤ ∑ _k : Fin 4, m ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        change hs2 (Ad (uInv x) (J k x)) ≤ _
        rw [← hs_sq, hs_Ad_unitary (SupportCont.unitary_inv (G.unitary _ (huG x)))]
        exact pow_le_pow_left₀ (hs_nonneg _)
          ((hs_le_opNorm (NeZero.pos N) _).trans (hJn k x)) 2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hzero : DsUc U' 0 = 0 := by
    funext i x
    simp [DsUc, Dbw, Ad]
  have key := (@hGs T hTl hm hTr B α D hW.hwide hreg hα' hαa hBc u huG)
    (y := y.1) (y' := p.1) p.2 (J := AdF1 uInv J) (F := 2 * m) (by positivity)
    hJs hJamp (β := β) hβ₀ hβ₁ i ν ζ (Zβ := Zβ) (Zi := Zi) hZβ hZi
    (fun x hx => hζ x (by exact_mod_cast hx)) hζi
    (fun x x' hd => hζb x x' (by exact_mod_cast hd))
  rw [hJ₂, hzero, add_zero] at key
  let W := (SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u
  let f (_ : Unit) (x : Site (SequenceAverages.N0 T)) :=
    (ζ x : ℂ) • signedDiff d (s : ℂ) U' ν ((P J) i) x
  have hKbd : holderNorm T.L T.k W β f ≤
      s * ((aK / aY) ^ β * ((Zβ + Zi) * (K * aY * E * (2 * m)))) := by
    dsimp only [f, W, U', P, s]
    refine key.trans_eq ?_
    dsimp only [s, aK, aY, aB, K, E, Cs, ρ] <;> ring
  have hSmall : holderNorm T.L (T.toDomSeq.sc y.1) W β f ≤
      s * (Zβ + Zi) * K * aY * E * (2 * m) := by
    refine ((holderNorm_scale_le T.Lpos (T.toDomSeq.sc_le y.1) W hβ₀.le f).trans
      (mul_le_mul_of_nonneg_left hKbd (by positivity))).trans_eq ?_
    have haY := aB_pos T y
    have haK : 0 < aK := pow_pos (by exact_mod_cast T.Lpos) _
    have hc : aY / aK * (aK / aY) = 1 := by
      rw [div_mul_div_cancel₀ haK.ne', div_self haY.ne']
    have hp : (aY / aK) ^ β * (aK / aY) ^ β = 1 := by
      rw [← Real.mul_rpow (div_nonneg haY.le haK.le) (div_nonneg haK.le haY.le), hc, Real.one_rpow]
    calc
      _ = ((aY / aK) ^ β * (aK / aY) ^ β) *
          (s * (Zβ + Zi) * K * aY * E * (2 * m)) := by
        change (aY / aK) ^ β * _ = _
        ring
      _ = _ := by rw [hp, one_mul]
  simpa only [vectorSignedDiff_apply] using hSmall

set_option maxHeartbeats 6500000 in
-- Keep the scaled norm and the boundary frame comparison in the same estimate.
/-- The actual clipped inverse with a cutoff signed gradient, on a
positive-scale local block. The pointwise gradient bound supplies the
transport-comparison term. -/
theorem clipped_cube_vector_signed_holder_of_agree (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 T))) J →
              (∀ i x, ‖J i x‖ ≤ m) →
              ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (β Zβ Zi F : ℝ), 0 < β → β < 1 →
                0 ≤ Zβ → 0 ≤ Zi →
                (∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) →
                (∀ x, |ζ x| ≤ Zi) →
                (∀ x x', Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 →
                  |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β) →
                (∀ x, ‖(ζ x : ℂ) • vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U ν (P J) i x‖ ≤ F) →
                holderNorm T.L (T.toDomSeq.sc y.1) U β
                  (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff d (SequenceAverages.a0 T : ℂ) U ν (P J) i x) ≤
                    SequenceAverages.a0 T * (Zβ + Zi) *
                      (signedSmallFieldHolderCoeff d T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β *
                        (16 * (T.L : ℝ) ^ 4 * Cs)) * aB T y *
                          Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1)) * (2 * m) +
                    12 * T.L * α * F := by
  obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
    pure_clipped_vector_signed_holder d G hGc hG hconn L hL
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
  have hSmall := hGs T hTl hm hTr B α D hW hreg hα' hαa hBc u huG
    y p i ν J m hmJ hJ hJn ζ β Zβ Zi hβ₀ hβ₁ hZβ hZi hζ hζi hζb
  have hReg := regField_truncD (fun x hx => (hW.hwide x hx).1) hreg hα'
  have hFrame := signed_gradient_cutoff_holder_frame_positive hW hRM hReg hα' hαL Uc u
    (fun x => G.unitary _ (huG x)) hUU (P J)
    (fun i x hx => GsD_out hG T U' 1 D ha₀ J i hx) (s : ℂ) d ν i y hyPos hβ₀.le hβ₁.le ζ hζ hF
  exact hFrame.trans (add_le_add hSmall (le_refl _))

set_option maxHeartbeats 6500000 in
-- Keep the scaled norm and the boundary frame comparison in the same estimate.
/-- The actual clipped inverse with a cutoff forward gradient, on a
positive-scale local block. The pointwise gradient bound supplies the
transport-comparison term. -/
theorem clipped_cube_vector_forward_holder_of_agree (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 T))) J →
              (∀ i x, ‖J i x‖ ≤ m) →
              ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (β Zβ Zi F : ℝ), 0 < β → β < 1 →
                0 ≤ Zβ → 0 ≤ Zi →
                (∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0) →
                (∀ x, |ζ x| ≤ Zi) →
                (∀ x x', Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 →
                  |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y.1) ^ β) →
                (∀ x, ‖(ζ x : ℂ) • vectorDfw (SequenceAverages.a0 T : ℂ) U ν (P J) i x‖ ≤ F) →
                holderNorm T.L (T.toDomSeq.sc y.1) U β
                  (fun (_ : Unit) x => (ζ x : ℂ) • vectorDfw (SequenceAverages.a0 T : ℂ) U ν (P J) i x) ≤
                    SequenceAverages.a0 T * (Zβ + Zi) *
                      (Kh T N ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β *
                        (16 * (T.L : ℝ) ^ 4 * Cs)) * aB T y *
                          Real.exp (-(7 / 8 * ρ * T.dF y.1 p.1)) * (2 * m) +
                    12 * T.L * α * F := by
  simpa only [vectorSignedDiff, ite_true, signedSmallFieldHolderCoeff] using
    clipped_cube_vector_signed_holder_of_agree true G hGc hG hconn L hL


end WalkLocal
end CoreLean

