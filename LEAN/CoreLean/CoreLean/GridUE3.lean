module

public import CoreLean.GridU17
public import CoreLean.GridUE2
public import CoreLean.GridUJ4

@[expose] public section

/-! # The families of `lem:unit-second-entry`(ii) and (iii) under grid maps

The family of (ii) (`useFams.K`) is, as the family of `lem:unit-form-walks`(i), the family of the products
`1_Sπ𝒞^T_□𝒦_ι𝒞^U_□'1_S`, with the middle family `𝒦 = s²R_{𝖻(𝒪)}(Y + 𝒵)^{-1}πR_{𝖻(𝒪)} ∪ 𝒥` made of the products of
`(Y + 𝒵)^{-1}` with the chains of `𝒲` (the second part of `lem:perturbed-block-inverse`, `famTransport_pbJ`) and of
the currents `𝒥_κ` on the doubled walks of `𝒯^{(1)}` (`famTransport_jTerm`) (`famTransport_uM`, `famTransport_uKf`).
The family of (iii) is `K₀(x) ∪ K₀(x)·chains(−K_f·K₀(x))` for the family `K₀(x)` of `lem:unit-inverse-walks`(iv)
(`famTransport_uKx`).
* `WGrid.famTransport_pbJ`, `WGrid.famTransport_uM`, `WGrid.famTransport_uKf`, `WGrid.famTransport_uKx`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid)

section PbJ

variable {RW : ℕ} {IY IZ IY' IZ' : Type} {ωY : IY → RWalk G.hD RW} {ωZ : IZ → RWalk G.hD RW}
  {ωY' : IY' → RWalk G.hD' RW} {ωZ' : IZ' → RWalk G.hD' RW}
  {KY : IY → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {KZ : IZ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {KY' : IY' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {KZ' : IZ' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- **`eq:walk-locality` for the products of the perturbed inverse**: the second part `Y⁻¹_κ𝒲_{ι₁}⋯𝒲_{ιₙ}` of the
family of `lem:perturbed-block-inverse`. -/
theorem famTransport_pbJ
    (hY : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωY KY ωY' KY')
    (hZ : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωZ KZ ωZ' KZ') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (pbJPW ωY ωZ) (fun j Φ => pbK (ωY := ωY) (ωZ := ωZ) KY KZ (Sum.inr j) Φ)
      (pbJPW ωY' ωZ') (fun j Φ => pbK (ωY := ωY') (ωZ := ωZ') KY' KZ' (Sum.inr j) Φ) := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  have hW := ((G.famTransport_prodW hZ hY).comp_left
    (-ContinuousLinearMap.id ℂ (LBond G.T → Matrix (Fin N) (Fin N) ℂ))
    (-ContinuousLinearMap.id ℂ (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)) G.negD).congr
    (K₂ := fun t Φ => -((KZ t.1.1 Φ).comp (KY t.1.2 Φ)))
    (K₂' := fun t Φ => -((KZ' t.1.1 Φ).comp (KY' t.1.2 Φ)))
    (fun t Φ => ContinuousLinearMap.ext fun v => rfl) (fun t Φ => ContinuousLinearMap.ext fun v => rfl)
  have hS := FamTransport.chains hW (gwChainW _) (fun _ => rfl) (gwChainW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  exact (G.famTransport_prodW hY hS).equiv (pbEquiv ωY ωZ) (pbEquiv ωY' ωZ')

end PbJ

variable {GG : GaugeGroup N} (hG : GG.LieInput) {RW : ℕ} (hRW : 2 ≤ RW) {RX : ℕ} (hRXW : RX ≤ RW) (γb : ℝ)
  {ccube cE cGam cGam' γ β : ℝ}

local notation "QG" => QGamXT (S := G.T) (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX cGam RW G.n cGam' γ β

variable (hL5 : 2 ≤ hS G.T) (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX) (hγ : 0 < γ)
  (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
  (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
  (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
  (hBIW : G.BIWConv hG hRW γb RX ccube cE)
  (hsupp : ∀ t Φ s (c : LBond G.T), WalkFamilies.cm c ∉ enl (tωTm G.hD hRW hRXW t).first.1 0 →
    tKTm G.hme G.heM G.hD GG hG hRW hRXW γb t Φ s c = 0)
  (hsuppT : ∀ t Φ s (c : LBond G.T),
    WalkFamilies.cm c ∉ enl (uωTT G.mw G.hmw G.hC (G.uP hG hRW hRXW γb) t).first.1 0 →
    uKTT G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb) t Φ s c = 0)
  (hbO : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
    RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c)

include hL5 hRW0 hRWX hγ hρd hsm hsm' hRX hBIW hsupp hsuppT hbO

/-- **`eq:walk-locality` for the middle family `s²R_{𝖻(𝒪)}(Y + 𝒵)^{-1}πR_{𝖻(𝒪)} ∪ 𝒥` of (ii)** on `𝔔_{ΓX}`, with the
data of `𝒯^{(1)}` vanishing off the bonds with their initial site in `□̃_0⁰` of the first cube. -/
theorem famTransport_uM :
    FamTransport G.τ G.hk G.transportD G.transportD QG (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim (pbJPW (uωY G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uωZ G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)))
        (fun t => (uωTT G.mw G.hmw G.hC (G.uP hG hRW hRXW γb) t).double))
      (Sum.elim (fun j (Φ'' : Quad G.T N) => ((((sp G.S.L G.S.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S G.n (bO G.S G.n)).comp
          ((uK₁ G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb) (Sum.inr j) Φ'').comp
            ((projD hG G.T).comp (restrS G.S G.n (bO G.S G.n)))))
        (fun t Φ => jTerm G.mw G.hmw G.hC (uωTT G.mw G.hmw G.hC (G.uP hG hRW hRXW γb) t)
          (uKTT G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb) t) Φ))
      (Sum.elim (pbJPW (uωY G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uωZ G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)))
        (fun t => (uωTT G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb) t).double))
      (Sum.elim (fun j (Φ'' : Quad G.T' N) => ((((sp G.S'.L G.S'.k G.n) ^ 2 : ℝ) : ℂ) •
            restrS G.S' G.n (bO G.S' G.n)).comp
          ((uK₁ G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb) (Sum.inr j) Φ'').comp
            ((projD hG G.T').comp (restrS G.S' G.n (bO G.S' G.n)))))
        (fun t Φ => jTerm G.mw G.hmw' G.hC' (uωTT G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb) t)
          (uKTT G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb) t) Φ)) := by
  have hY : FamTransport G.τ G.hk G.transportD G.transportD QG (fun ω => ω.X) (fun ω => ω.X)
      (uωY G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKY G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uωY G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKY G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
    unfold uωY uKY uωYB uωGr uKGr uP uP' useAtIn
    dsimp only
    have h := (G.famTransport_mwY hG hRW hRXW γb hρd (QY_reset ccube cE RX) hsm hsm' hRX hBIW.1 hBIW.2).mono_dom
      (𝔔₀ := QG) fun q r _ h => (qGamXT_sub_qXT hRW0 hRWX q r h).1
    convert h using 2
  have hJ := G.famTransport_pbJ hY (G.famTransport_uZ hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hBIW hsupp)
  have hJ1 := (hJ.comp_right (T₁ := G.transportD) ((projD hG G.T).comp (restrS G.S G.n (bO G.S G.n)))
    ((projD hG G.T').comp (restrS G.S' G.n (bO G.S' G.n))) fun g => by
      show projD hG G.T' (restrS G.S' G.n (bO G.S' G.n) (G.transportD g)) =
        G.transportD (projD hG G.T (restrS G.S G.n (bO G.S G.n) g))
      rw [G.restrS_bO_tr hbO]
      exact G.projD_tr hG _).comp_left (T₃ := G.transportD)
    ((((sp G.S.L G.S.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S G.n (bO G.S G.n))
    ((((sp G.S'.L G.S'.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S' G.n (bO G.S' G.n)) fun g => by
      show (((sp G.S'.L G.S'.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S' G.n (bO G.S' G.n) (G.transportD g) =
        G.transportD ((((sp G.S.L G.S.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S G.n (bO G.S G.n) g)
      rw [G.sp_eq, G.restrS_bO_tr hbO]
      exact (G.transportDl.map_smul _ _).symm
  have hT := G.famTransport_jTerm hL5 hsm hbO
    (G.famTransport_uTT (cGam := cGam) (cGam' := cGam') (β := β) hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hBIW
      hsupp) hsuppT
  exact FamTransport.sum_congr (hJ1.sumElim hT) (fun j Φ => rfl) (fun t Φ => rfl) (fun j Φ => rfl)
    (fun t Φ => rfl)

/-- **`eq:walk-locality` for the family of `lem:unit-second-entry`(ii)** (`useFams.K`: the products
`1_Sπ𝒞^T_□𝒦_ι𝒞^U_□'1_S` with the middle family `famTransport_uM`) on `𝔔_{ΓX}`, for sets of bonds `S`, `S'`
corresponding at the bonds with their first end in `X`. -/
theorem famTransport_uKf {Sb : Set (Fin 4 × Site (nn (hS G.S) G.S.mT G.S.k G.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS G.S') G.S'.mT G.S'.k G.n))}
    (hSb : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      ((∃ b ∈ Sb, ((G.n, RetainedGauge.levelPoint G.S G.n b.2, b.1) : ℕ × Tor (ellT G.S.L G.S.mT) × Fin 4) = c.1) ↔
        ∃ b' ∈ Sb', ((G.n, RetainedGauge.levelPoint G.S' G.n b'.2, b'.1) : ℕ × Tor (ellT G.S'.L G.S'.mT) × Fin 4) =
          (G.lbMap c hc).1)) :
    FamTransport G.τ G.hk G.transportD G.transportD QG (fun ω => ω.X) (fun ω => ω.X)
      (useFams G.mw G.hmw G.hC hG Sb (G.uP hG hRW hRXW γb)).ω (useFams G.mw G.hmw G.hC hG Sb (G.uP hG hRW hRXW γb)).K
      (useFams G.mw G.hmw' G.hC' hG Sb' (G.uP' hG hRW hRXW γb)).ω
      (useFams G.mw G.hmw' G.hC' hG Sb' (G.uP' hG hRW hRXW γb)).K := by
  have hP := G.famTransport_prodW (G.famTransport_hchatT hL5 QG RW)
    (G.famTransport_prodW (G.famTransport_uM hG hRW hRXW γb hL5 hRW0 hRWX hγ hρd hsm hsm' hRX hBIW hsupp hsuppT hbO)
      (G.famTransport_hchat hL5 QG RW))
  have hP1 := hP.comp_left (T₃ := G.transportD) ((restrS G.S G.n Sb).comp (projD hG G.T))
    ((restrS G.S' G.n Sb').comp (projD hG G.T')) fun g => by
      show restrS G.S' G.n Sb' (projD hG G.T' (G.transportD g)) = G.transportD (restrS G.S G.n Sb (projD hG G.T g))
      rw [G.projD_tr hG, G.restrS_tr hSb]
  have hP2 := hP1.comp_right (T₁ := G.transportD) (restrS G.S G.n Sb) (restrS G.S' G.n Sb') fun g =>
    G.restrS_tr hSb g
  unfold useFams
  dsimp only
  exact hP2.congr (fun ι Φ => (ContinuousLinearMap.comp_assoc _ _ _).symm)
    (fun ι Φ => (ContinuousLinearMap.comp_assoc _ _ _).symm)

omit hL5 hRW0 hRWX hγ hρd hsm hsm' hRX hBIW hsupp hsuppT hbO in
/-- The transport of the data commutes with the negation. -/
lemma transportD_neg (g : LBond G.T → Matrix (Fin N) (Fin N) ℂ) : G.transportD (-g) = -G.transportD g :=
  map_neg G.transportDl g

/-- **`eq:walk-locality` for the family of `lem:unit-second-entry`(iii)**: `K₀(x) ∪ K₀(x)·chains(−K_f·K₀(x))` from the
transport of the family `K₀(x)` of `lem:unit-inverse-walks`(iv), on `𝔔_{ΓX}`. -/
theorem famTransport_uKx {Sb : Set (Fin 4 × Site (nn (hS G.S) G.S.mT G.S.k G.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS G.S') G.S'.mT G.S'.k G.n))}
    (hSb : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      ((∃ b ∈ Sb, ((G.n, RetainedGauge.levelPoint G.S G.n b.2, b.1) : ℕ × Tor (ellT G.S.L G.S.mT) × Fin 4) = c.1) ↔
        ∃ b' ∈ Sb', ((G.n, RetainedGauge.levelPoint G.S' G.n b'.2, b'.1) : ℕ × Tor (ellT G.S'.L G.S'.mT) × Fin 4) =
          (G.lbMap c hc).1))
    {J₀ J₀' : Type} {ω₀ : J₀ → RWalk G.hD RW} {ω₀' : J₀' → RWalk G.hD' RW}
    {K₀ : J₀ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K₀' : J₀' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (h₀ : FamTransport G.τ G.hk G.transportD G.transportD QG (fun ω => ω.X) (fun ω => ω.X) ω₀ K₀ ω₀' K₀') :
    FamTransport G.τ G.hk G.transportD G.transportD QG (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim ω₀ (prodW ω₀ (serW (prodW (useFams G.mw G.hmw G.hC hG Sb (G.uP hG hRW hRXW γb)).ω ω₀))))
      (Sum.elim K₀ (prodK (ω := ω₀) (ω' := serW (prodW (useFams G.mw G.hmw G.hC hG Sb (G.uP hG hRW hRXW γb)).ω ω₀))
        K₀ (serK (ω := prodW (useFams G.mw G.hmw G.hC hG Sb (G.uP hG hRW hRXW γb)).ω ω₀)
          (prodK (ω := (useFams G.mw G.hmw G.hC hG Sb (G.uP hG hRW hRXW γb)).ω) (ω' := ω₀)
            (fun ι Φ => -(useFams G.mw G.hmw G.hC hG Sb (G.uP hG hRW hRXW γb)).K ι Φ) K₀))))
      (Sum.elim ω₀' (prodW ω₀' (serW (prodW (useFams G.mw G.hmw' G.hC' hG Sb' (G.uP' hG hRW hRXW γb)).ω ω₀'))))
      (Sum.elim K₀' (prodK (ω := ω₀')
        (ω' := serW (prodW (useFams G.mw G.hmw' G.hC' hG Sb' (G.uP' hG hRW hRXW γb)).ω ω₀'))
        K₀' (serK (ω := prodW (useFams G.mw G.hmw' G.hC' hG Sb' (G.uP' hG hRW hRXW γb)).ω ω₀')
          (prodK (ω := (useFams G.mw G.hmw' G.hC' hG Sb' (G.uP' hG hRW hRXW γb)).ω) (ω' := ω₀')
            (fun ι Φ => -(useFams G.mw G.hmw' G.hC' hG Sb' (G.uP' hG hRW hRXW γb)).K ι Φ) K₀')))) := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  have hf := (G.famTransport_uKf (cGam := cGam) (cGam' := cGam') (β := β) hG hRW hRXW γb hL5 hRW0 hRWX hγ hρd hsm hsm' hRX hBIW hsupp hsuppT hbO hSb).neg
    G.transportD_neg
  have hS' := FamTransport.chains (G.famTransport_prodW hf h₀) (serW _) (fun _ => rfl) (serW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  exact h₀.sumElim (G.famTransport_prodW h₀ hS')

end WGrid

end GridMaps
end CoreLean
