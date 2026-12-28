module

public import CoreLean.GridUE1

@[expose] public section

/-! # The families of `lem:unit-second-entry`(i) and of `𝒯^{(1)}` under grid maps

At the inputs of the proof (`useAtIn`, here `uP`, `uP'`), on `𝔔_{ΓX}` (`QGamXT`): the family of `𝒫 = h² − Dh²Λ`
(`famTransport_uPc`, with the multiplication by `h²_□` on `1`-forms of one cube, `famTransport_hmul1`), of
`ℛ^{(1)} = ℛ ∪ G𝒫^TΔ^{(2)}𝒫` (`famTransport_uR1`, from `lem:landau-walks`(i), `famTransport_gpt`, and the family
`Δ^{(2)}` of `lem:second-operator-walks`), its chains with `G` and with `𝔰 ↦ Gf_𝔰` (`famTransport_uO`,
`famTransport_uO'`; the families of (i)), `𝒵 = Qh²(Σℛ^{(1)n})GQ^*h̄²` (`famTransport_uZ`), `(Y + 𝒵)^{-1}`
(`famTransport_uK1`, by `lem:perturbed-block-inverse`), and `𝒯^{(1)}` (`famTransport_uTT`), under the hypotheses of
the transports of `lem:second-operator-walks` (the convergence `BIWConv` of the local series of `(Y + 𝒵)^{-1}` in both
settings, and the data of `(𝒯_κ)` vanishing off the bonds with their initial site in `□̃_0⁰` of the first cube), with
`R_W ∉ {0, R_X}` (`𝔔_{ΓX} ⊆ 𝔔_X`).
* `WGrid.uP`, `WGrid.uP'`, `WGrid.famTransport_hmul1`, `WGrid.famTransport_uPc`, `WGrid.famTransport_uR1`,
  `WGrid.famTransport_uSer`, `WGrid.famTransport_uO`, `WGrid.famTransport_uO'`, `WGrid.famTransport_uZ`,
  `WGrid.famTransport_uK1`, `WGrid.famTransport_uTT`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages PairConcrete

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid) {GG : GaugeGroup N} (hG : GG.LieInput) {RW : ℕ} (hRW : 2 ≤ RW) {RX : ℕ} (hRXW : RX ≤ RW)
  (γb : ℝ)

/-- The input families of `lem:unit-second-entry` of the proof in the first setting. -/
abbrev uP : USEIn (N := N) G.mw G.hmw G.hC G.hD RW RX :=
  useAtIn G.mw G.hmw G.hC hG G.hD G.hme G.heM RW RX hRW hRXW γb

/-- The input families of `lem:unit-second-entry` of the proof in the second setting. -/
abbrev uP' : USEIn (N := N) G.mw G.hmw' G.hC' G.hD' RW RX :=
  useAtIn G.mw G.hmw' G.hC' hG G.hD' G.hme G.heM' RW RX hRW hRXW γb

/-- **`eq:walk-locality` for the multiplications `h²_□` of `1`-forms** of one cube. -/
theorem famTransport_hmul1 (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (walkZ G.hD RW) (fun q (_ : Quad G.T N) => hmul1L (h2D G.hD q.1)) (walkZ G.hD' RW)
      (fun q (_ : Quad G.T' N) => hmul1L (h2D G.hD' q.1)) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (by norm_num) _ _ fun q q' hq' Φ Φ' hok _ _ f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    funext μ'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    refine Eq.trans ?_ ((G.h2_transport hok (f μ)).trans (GridMap.transportF1_apply G.τ G.X (hmul1L (h2D G.hD q.1) f) μ).symm)
    exact congrArg (hmulL (h2D G.hD' (G.cm q.1))) (GridMap.transportF1_apply G.τ G.X f μ)

/-- **`eq:walk-locality` for the family of `𝒫 = h² − Dh²Λ`.** -/
theorem famTransport_uPc (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (uωPc G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKPc G.mw G.hmw G.hC (G.uP hG hRW hRXW γb))
      (uωPc G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKPc G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) := by
  unfold uωPc uKPc
  exact (G.famTransport_hmul1 𝔔 RW).sumElim
    ((G.famTransport_prodW (G.famTransport_luD 𝔔 RW) (G.famTransport_vwL hG 𝔔 hRW hρd)).neg G.transportF1_neg)

/-- **`eq:walk-locality` for the family of `G𝒫^T`** at the inputs of the proof. -/
theorem famTransport_uGP (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (uωGP G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKGP G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uωGP G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKGP G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
  have h := G.famTransport_gpt (RW := RW) hG 𝔔 hρd hRW
  unfold uωGP uKGP uωGr uKGr uP uP' useAtIn
  dsimp only
  convert h using 2

/-- **`eq:walk-locality` for the family of `G` at the reset quadruple**, lifted to `R_W`, at the inputs of the proof. -/
theorem famTransport_uGr (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (uωGr G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKGr G.mw G.hmw G.hC (G.uP hG hRW hRXW γb))
      (uωGr G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKGr G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) := by
  have h := G.famTransport_reset ((G.famTransport_gws hG hρd (fun _ _ => Set.univ) two_le_two_nat).lift hRW)
    (𝔔 := 𝔔) fun _ _ _ _ _ _ _ _ => Set.mem_univ _
  unfold uωGr uKGr uP uP' useAtIn
  dsimp only
  convert h using 2

/-- **`eq:walk-locality` for the family of `𝔰 ↦ Gf_𝔰`** at the inputs of the proof. -/
theorem famTransport_uGW (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (G.uP hG hRW hRXW γb).ωGW (G.uP hG hRW hRXW γb).KGW (G.uP' hG hRW hRXW γb).ωGW
      (G.uP' hG hRW hRXW γb).KGW := by
  have h := G.famTransport_dw hG hρd 𝔔 hRW
  unfold uP uP' useAtIn
  dsimp only
  convert h using 2

variable {ccube cE cGam cGam' γ β : ℝ}

local notation "QG" => QGamXT (S := G.T) (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX cGam RW G.n cGam' γ β

variable (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX) (hγ : 0 < γ)
  (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
  (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
  (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
  (hS : G.BIWConv hG hRW γb RX ccube cE)
  (hsupp : ∀ t Φ s (c : LBond G.T), WalkFamilies.cm c ∉ enl (tωTm G.hD hRW hRXW t).first.1 0 →
    tKTm G.hme G.heM G.hD GG hG hRW hRXW γb t Φ s c = 0)

include hRW0 hRWX hγ hρd hsm hsm' hRX hS hsupp

/-- **`eq:walk-locality` for the family `Δ^{(2)}`** at the inputs of the proof, on `𝔔_{ΓX}`. -/
theorem famTransport_uD2 :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QG (fun ω => ω.X)
      (fun ω => ω.X) (uωD2 G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKD2 G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uωD2 G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKD2 G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
  have hΔ := (G.famTransport_tΔ hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp).mono_dom (𝔔₀ := QG)
    fun q r _ h => qGamXT_sub_qXT hRW0 hRWX q r h
  unfold uωD2 uKD2 uωTm uKTm uωM uKM uωY uKY uωYB uωGr uKGr uP uP' useAtIn
  dsimp only
  convert hΔ using 2

/-- **`eq:walk-locality` for the family of `ℛ^{(1)} = ℛ ∪ G𝒫^TΔ^{(2)}𝒫`** on `𝔔_{ΓX}`. -/
theorem famTransport_uR1 :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QG (fun ω => ω.X)
      (fun ω => ω.X) (uωR1 G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKR1 G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uωR1 G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKR1 G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
  have hR : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QG
      (fun ω => ω.X) (fun ω => ω.X) (G.uP hG hRW hRXW γb).ωR (G.uP hG hRW hRXW γb).KR
      (G.uP' hG hRW hRXW γb).ωR (G.uP' hG hRW hRXW γb).KR := by
    unfold uP uP' useAtIn
    dsimp only
    have h := (G.famTransport_lwR hG hRW (c := ccube) (β := β) hγ hρd).mono_dom (𝔔₀ := QG)
      fun q r _ h => qGamXT_sub_qvT q r h
    convert h using 2
  unfold uωR1 uKR1
  exact hR.sumElim (G.famTransport_prodW (G.famTransport_prodW (G.famTransport_uGP hG hRW hRXW γb QG hρd)
    (G.famTransport_uD2 hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hS hsupp))
    (G.famTransport_uPc hG hRW hRXW γb QG hρd))

/-- **`eq:walk-locality` for the chains of `ℛ^{(1)}`** on `𝔔_{ΓX}`. -/
theorem famTransport_uSer :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QG (fun ω => ω.X)
      (fun ω => ω.X) (serW (uωR1 G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)))
      (serK (ω := uωR1 G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKR1 G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb)))
      (serW (uωR1 G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)))
      (serK (ω := uωR1 G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb))
        (uKR1 G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb))) := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  exact FamTransport.chains (G.famTransport_uR1 hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hS hsupp) (serW _)
    (fun _ => rfl) (serW _) (fun _ => rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl

/-- **`eq:walk-locality` for the family of `lem:unit-second-entry`(i) with `G`**: the products of the chains of
`ℛ^{(1)}` with `G` at the reset quadruple, on `𝔔_{ΓX}`. -/
theorem famTransport_uO :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QG (fun ω => ω.X)
      (fun ω => ω.X) (uωO G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKO G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uωO G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKO G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
  unfold uωO uKO
  exact G.famTransport_prodW (G.famTransport_uSer hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hS hsupp)
    (G.famTransport_uGr hG hRW hRXW γb QG hρd)

/-- **`eq:walk-locality` for the family of `lem:unit-second-entry`(i) with `𝔰 ↦ Gf_𝔰`** on `𝔔_{ΓX}`. -/
theorem famTransport_uO' :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (G.τ.transportF1 (N := N) G.X) QG (fun ω => ω.X)
      (fun ω => ω.X) (uωO' G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKO' G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uωO' G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKO' G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
  unfold uωO' uKO'
  exact G.famTransport_prodW (G.famTransport_uSer hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hS hsupp)
    (G.famTransport_uGW hG hRW hRXW γb QG hρd)

/-- **`eq:walk-locality` for the family of `𝒵 = Qh²(Σℛ^{(1)n})GQ^*h̄²`** on `𝔔_{ΓX}`. -/
theorem famTransport_uZ :
    FamTransport G.τ G.hk G.transportD G.transportD QG (fun ω => ω.X)
      (fun ω => ω.X) (uωZ G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKZ G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uωZ G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKZ G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
  unfold uωZ uKZ
  exact G.famTransport_prodW (G.famTransport_luQ QG RW)
    (G.famTransport_prodW (G.famTransport_uO hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hS hsupp)
      (G.famTransport_luQs QG RW))

/-- **`eq:walk-locality` for the family of `(Y + 𝒵)^{-1}` with the second `𝒵`** (`lem:perturbed-block-inverse`) on
`𝔔_{ΓX}`. -/
theorem famTransport_uK1 :
    FamTransport G.τ G.hk G.transportD G.transportD QG (fun ω => ω.X)
      (fun ω => ω.X) (uω₁ G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uK₁ G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uω₁ G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uK₁ G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
  have hY₀ := (G.famTransport_mwY hG hRW hRXW γb hρd (QY_reset ccube cE RX) hsm hsm' hRX hS.1 hS.2).mono_dom
    (𝔔₀ := QG) fun q r _ h => (qGamXT_sub_qXT hRW0 hRWX q r h).1
  have hY : FamTransport G.τ G.hk G.transportD G.transportD QG (fun ω => ω.X)
      (fun ω => ω.X) (uωY G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKY G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uωY G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKY G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
    unfold uωY uKY uωYB uωGr uKGr uP uP' useAtIn
    dsimp only
    convert hY₀ using 2
  unfold uω₁ uK₁
  exact G.famTransport_pb hY (G.famTransport_uZ hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hS hsupp)

/-- **`eq:walk-locality` for the family of `𝒯^{(1)}`** on `𝔔_{ΓX}`. -/
theorem famTransport_uTT :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) G.transportD QG (fun ω => ω.X)
      (fun ω => ω.X) (uωTT G.mw G.hmw G.hC (G.uP hG hRW hRXW γb)) (uKTT G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb))
      (uωTT G.mw G.hmw' G.hC' (G.uP' hG hRW hRXW γb)) (uKTT G.mw G.hmw' G.hC' hG (G.uP' hG hRW hRXW γb)) := by
  unfold uωTT uKTT
  exact G.famTransport_trip3 (G.famTransport_uK1 hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hS hsupp)
    (G.famTransport_luQ QG RW) ((G.famTransport_uGW hG hRW hRXW γb QG hρd).sumElim
      (G.famTransport_uO' hG hRW hRXW γb hRW0 hRWX hγ hρd hsm hsm' hRX hS hsupp))

end WGrid

end GridMaps
end CoreLean
