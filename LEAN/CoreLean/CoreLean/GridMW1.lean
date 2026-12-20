import CoreLean.GridMW0

/-! # The families of `lem:minimiser-walks` under grid maps

The families of `lem:minimiser-walks` (`MWXBody`, `MWBody`) are built from `Q h_□²`, `Q^* h̄_□²`, the family of `G` at
the reset quadruple, the family of `𝒵`, the families of `lem:landau-walks`, and the constructions of
`lem:block-inverse-walks` and `lem:perturbed-block-inverse`. We name them (`mwKQ`, …, `mwKT`, the same terms as the
`let`s of `MWXBody` and `MWBody`) and transport each from the transports of its constituents: `Y = Qh²·G·Q^*h̄²`
(`famTransport_mwYB`), `(Y + 𝒵)^{-1}` (`famTransport_mwY`, at quadruples at which the local series converge in both
settings), `Qh²·(G_π - G)·Q^*h̄²` (`famTransport_mwZ`), `(QG_πQ^* + 𝒵)^{-1}` (`famTransport_mwM`), and the products of
(i), (ii), (iii) (`famTransport_mwH`, `famTransport_mwH0`, `famTransport_mwT`).
* `admissible_reset`, `mwKQ` … `mwKT`, `WGrid.famTransport_zop`, `WGrid.famTransport_mwYB`, `WGrid.famTransport_mwY`,
  `WGrid.famTransport_mwZ`, `WGrid.famTransport_mwM`, `WGrid.famTransport_mwH`, `WGrid.famTransport_mwH0`,
  `WGrid.famTransport_mwT`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ} [NeZero N]

section Families

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **Admissibility passes to the reset** for families of local domains which contain the resets of their
quadruples. -/
lemma admissible_reset {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : ∀ q r (Φ : Quad S N), Φ ∈ 𝔔 q r → Φ.reset ∈ 𝔔 q r)
    {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N} (h : WalkFamilies.Admissible hD RW 𝔔 Y Φ) :
    WalkFamilies.Admissible hD RW 𝔔 Y Φ.reset :=
  fun q r hq hr hX => h𝔔 q r Φ (h q r hq hr hX)

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
  (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (GG : GaugeGroup N) (hG : GG.LieInput)
  (RW : ℕ) (hRW : 2 ≤ RW) {RX : ℕ} (hRXW : RX ≤ RW) (γb : ℝ)

/-- `Q h_□²` on the walks `(□)`. -/
abbrev mwKQ := fun (q : DCube hD) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
  (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U ∘ₗ
    HL (fun x => hWDir S hM hR hD q.1 x ^ 2))

/-- `Q^* h̄_□²` on the walks `(□)`. -/
abbrev mwKQs := fun (q : DCube hD) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
  (SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U ∘ₗ
    ConcretePairing.mulW (fun c : LBond S => (((hWDir S hM hR hD q.1 (initialFine S c)) ^ 2 : ℝ) : ℂ)))

/-- The walks of `G` (radii up to `2`) read with the radii up to `R_W`; the radius `2` is the proof constant
`two_le_two_nat` of `tωG`, since the families are reducible and two different proof terms of `2 ≤ 2` would make their
comparison unfold the family of `G`. -/
abbrev mwωGr := fun ι => (gwsW hD 2 two_le_two_nat ι).lift hRW

/-- The family of `G` at the reset quadruple `(𝐔, 0, 0, 0)`. -/
abbrev mwKGr := fun ι (Φ : Quad S N) => gwsK hme heM hD GG hG 2 two_le_two_nat ι Φ.reset

/-- The walks of `Y = Q h²·G·Q^*h̄²`. -/
abbrev mwωYB := tripleWalk (walkZ hD RW) (mwωGr hD RW hRW) (walkZ hD RW)

/-- The terms of `Y = Q h²·G·Q^*h̄²`. -/
abbrev mwKYB := fun (t : TripleIdx (walkZ hD RW) (mwωGr hD RW hRW) (walkZ hD RW)) (Φ : Quad S N) =>
  (mwKQ hD t.1.1 Φ).comp ((mwKGr hme heM hD GG hG t.1.2.1 Φ).comp (mwKQs hD t.1.2.2 Φ))

/-- The walks of `(Y + 𝒵)^{-1}`. -/
abbrev mwωY := biPW hD hRXW (mwωYB hD RW hRW)

/-- The terms of `(Y + 𝒵)^{-1}`. -/
abbrev mwKY := biPK hG hD hRXW γb (mwKYB hme heM hD GG hG RW hRW) (mwωYB hD RW hRW)

/-- The walks of `G_π - G` (`lem:landau-walks`(ii)). -/
abbrev mwωPd := lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW)

/-- The terms of `G_π - G`. -/
abbrev mwKPd := lwKP (ωW' := dwTW hD RW hRW) (ωV := vwTIIW hD RW hRW) (ωF := gwsW hD RW hRW)
  (dwTK hme heM hD GG hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD GG hG RW hRW)

/-- The walks of `Qh²·(G_π - G)·Q^*h̄²`. -/
abbrev mwωZ := trip3W (walkZ hD RW) (mwωPd hD RW hRW) (walkZ hD RW)

/-- The terms of `Qh²·(G_π - G)·Q^*h̄²`. -/
abbrev mwKZ := lbKZ (ωQ := walkZ hD RW) (ωP := mwωPd hD RW hRW) (ωQs := walkZ hD RW) (mwKQ hD)
  (mwKPd hme heM hD GG hG RW hRW) (mwKQs hD)

/-- The walks of `(QG_πQ^* + 𝒵)^{-1}`. -/
abbrev mwωM := Sum.elim (mwωY hD RW hRW hRXW) (pbJPW (mwωY hD RW hRW hRXW) (mwωZ hD RW hRW))

/-- The terms of `(QG_πQ^* + 𝒵)^{-1}`. -/
abbrev mwKM := pbK (ωY := mwωY hD RW hRW hRXW) (ωZ := mwωZ hD RW hRW) (mwKY hme heM hD GG hG RW hRW hRXW γb)
  (mwKZ hme heM hD GG hG RW hRW)

/-- The walks of `G_π`. -/
abbrev mwωP := Sum.elim (gwsW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW))

/-- The terms of `G_π`. -/
abbrev mwKP := lwKU (ωW' := dwTW hD RW hRW) (ωV := vwTIIW hD RW hRW) (ωF := gwsW hD RW hRW)
  (dwTK hme heM hD GG hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD GG hG RW hRW)

/-- The walks of `W_π`. -/
abbrev mwωW := Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))

/-- The terms of `W_π`. -/
abbrev mwKW := lwKU (ωW' := dwTW hD RW hRW) (ωV := vwTIIW hD RW hRW) (ωF := dwTW hD RW hRW)
  (dwTK hme heM hD GG hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (dwTK hme heM hD GG hG RW hRW)

/-- The terms of (i): `G_π·Q^*h̄²·(QG_πQ^* + 𝒵)^{-1}`. -/
abbrev mwKH := fun (t : Trip3 (mwωP hD RW hRW) (walkZ hD RW) (mwωM hD RW hRW hRXW)) (Φ : Quad S N) =>
  (mwKP hme heM hD GG hG RW hRW t.1.1 Φ).comp ((mwKQs hD t.1.2.1 Φ).comp
    (mwKM hme heM hD GG hG RW hRW hRXW γb t.1.2.2 Φ))

/-- The terms of (ii): `G·Q^*h̄²·(Y + 𝒵)^{-1}`. -/
abbrev mwKH0 := fun (t : Trip3 (mwωGr hD RW hRW) (walkZ hD RW) (mwωY hD RW hRW hRXW)) (Φ : Quad S N) =>
  (mwKGr hme heM hD GG hG t.1.1 Φ).comp ((mwKQs hD t.1.2.1 Φ).comp
    (mwKY hme heM hD GG hG RW hRW hRXW γb t.1.2.2 Φ))

/-- The terms of (iii): `(QG_πQ^* + 𝒵)^{-1}·Qh²·W_π`. -/
abbrev mwKT := fun (t : Trip3 (mwωM hD RW hRW hRXW) (walkZ hD RW) (mwωW hD RW hRW)) (Φ : Quad S N) =>
  (mwKM hme heM hD GG hG RW hRW hRXW γb t.1.1 Φ).comp ((mwKQ hD t.1.2.1 Φ).comp
    (mwKW hme heM hD GG hG RW hRW t.1.2.2 Φ))

end Families

namespace WGrid

variable (G : WGrid) {GG : GaugeGroup N} (hG : GG.LieInput)

/-- **`eq:walk-locality` for the family `(𝒵_□)`** on the walks `(□)`. -/
theorem famTransport_zop (m : ℝ) (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (walkZ G.hD RW)
      (fun q (_ : Quad G.T N) => zop hG m G.hD q.1) (walkZ G.hD' RW) (fun q (_ : Quad G.T' N) => zop hG m G.hD' q.1) :=
  G.famTransport_one _ _ 𝔔 RW _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    exact G.zop_transport hG m hok f

variable {RW : ℕ} (hRW : 2 ≤ RW) {RX : ℕ} (hRXW : RX ≤ RW) (γb : ℝ)

/-- **`eq:walk-locality` for `Y = Q h²·G·Q^*h̄²`** with `G` at the reset quadruple, for families of local domains
containing the resets of their quadruples. -/
theorem famTransport_mwYB (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (h𝔔 : ∀ q r (Φ : Quad G.T N), Φ ∈ 𝔔 q r → Φ.reset ∈ 𝔔 q r) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (mwωYB G.hD RW hRW) (mwKYB G.hme G.heM G.hD GG hG RW hRW)
      (mwωYB G.hD' RW hRW) (mwKYB G.hme G.heM' G.hD' GG hG RW hRW) := by
  have hg := (G.famTransport_gws hG hρd 𝔔 two_le_two_nat).lift hRW
  have hr : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (mwωGr G.hD RW hRW) (mwKGr G.hme G.heM G.hD GG hG)
      (mwωGr G.hD' RW hRW) (mwKGr G.hme G.heM' G.hD' GG hG) :=
    G.famTransport_reset hg
      (fun _ _ h => admissible_reset h𝔔 h)
  exact G.famTransport_triple (G.famTransport_luQ 𝔔 RW) hr (G.famTransport_luQs 𝔔 RW)

/-- **`eq:walk-locality` for `(Y + 𝒵)^{-1}`** (`lem:block-inverse-walks` for `Y = Q h²·G·Q^*h̄²`), at quadruples at
which the local series converge in both settings. -/
theorem famTransport_mwY (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (h𝔔 : ∀ q r (Φ : Quad G.T N), Φ ∈ 𝔔 q r → Φ.reset ∈ 𝔔 q r)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW (mwωYB G.hD RW hRW) q =>
        Aterm G.hD hG γb (mwKYB G.hme G.heM G.hD GG hG RW hRW) ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW (mwωYB G.hD' RW hRW) (G.cm q) =>
        Aterm G.hD' hG γb (mwKYB G.hme G.heM' G.hD' GG hG RW hRW) ι'.1 Φ') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (mwωY G.hD RW hRW hRXW) (mwKY G.hme G.heM G.hD GG hG RW hRW hRXW γb)
      (mwωY G.hD' RW hRW hRXW) (mwKY G.hme G.heM' G.hD' GG hG RW hRW hRXW γb) :=
  G.famTransport_biP hG hRXW γb hsm hsm' hRX
    ((G.famTransport_mwYB hG hRW hρd h𝔔).sumElim (G.famTransport_zop hG γb 𝔔 RW)) hs hs'

/-- **`eq:walk-locality` for `Qh²·(G_π - G)·Q^*h̄²`** (`cor:landau-block-inverse`(i)) on `𝔔^γ_v`. -/
theorem famTransport_mwZ {c γ β : ℝ} (hγ : 0 < γ)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk G.transportD G.transportD (QvT (S := G.T) (hM := G.hM) (hR := G.hR) (N := N) GG c γ β)
      (fun ω => ω.X) (fun ω => ω.X)
      (mwωZ G.hD RW hRW) (mwKZ G.hme G.heM G.hD GG hG RW hRW)
      (mwωZ G.hD' RW hRW) (mwKZ G.hme G.heM' G.hD' GG hG RW hRW) :=
  G.famTransport_trip3 (G.famTransport_luQ _ RW)
    (G.famTransport_lwP hG hRW hγ hρd (G.famTransport_gws hG hρd _ hRW)) (G.famTransport_luQs _ RW)

variable {ccube cE γ β : ℝ}

/-- **`eq:walk-locality` for `(QG_πQ^* + 𝒵)^{-1}`** (`lem:perturbed-block-inverse`) on `𝔔_X`, at quadruples at which
the local series of `(Y + 𝒵)^{-1}` converge in both settings. -/
theorem famTransport_mwM (hγ : 0 < γ) (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX)
        (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW (mwωYB G.hD RW hRW) q =>
        Aterm G.hD hG γb (mwKYB G.hme G.heM G.hD GG hG RW hRW) ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX)
        (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW (mwωYB G.hD' RW hRW) (G.cm q) =>
        Aterm G.hD' hG γb (mwKYB G.hme G.heM' G.hD' GG hG RW hRW) ι'.1 Φ') :
    FamTransport G.τ G.hk G.transportD G.transportD
      (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β) (fun ω => ω.X) (fun ω => ω.X)
      (mwωM G.hD RW hRW hRXW) (mwKM G.hme G.heM G.hD GG hG RW hRW hRXW γb)
      (mwωM G.hD' RW hRW hRXW) (mwKM G.hme G.heM' G.hD' GG hG RW hRW hRXW γb) := by
  have hY := (G.famTransport_mwY hG hRW hRXW γb hρd (QY_reset ccube cE RX) hsm hsm' hRX hs hs').mono_dom
    (𝔔₀ := QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β) fun q r _ h => h.1
  have hZ := (G.famTransport_mwZ hG hRW (c := ccube) (β := β) hγ hρd).mono_dom
    (𝔔₀ := QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β) fun q r _ h => h.2
  exact G.famTransport_pb hY hZ

/-- **`eq:walk-locality` for the family of `lem:minimiser-walks`(i)** on `𝔔_X`. -/
theorem famTransport_mwH (hγ : 0 < γ) (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX)
        (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW (mwωYB G.hD RW hRW) q =>
        Aterm G.hD hG γb (mwKYB G.hme G.heM G.hD GG hG RW hRW) ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX)
        (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW (mwωYB G.hD' RW hRW) (G.cm q) =>
        Aterm G.hD' hG γb (mwKYB G.hme G.heM' G.hD' GG hG RW hRW) ι'.1 Φ') :
    FamTransport G.τ G.hk G.transportD (G.τ.transportF1 (N := N) G.X)
      (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β) (fun ω => ω.X) (fun ω => ω.X)
      (trip3W (mwωP G.hD RW hRW) (walkZ G.hD RW) (mwωM G.hD RW hRW hRXW))
      (mwKH G.hme G.heM G.hD GG hG RW hRW hRXW γb)
      (trip3W (mwωP G.hD' RW hRW) (walkZ G.hD' RW) (mwωM G.hD' RW hRW hRXW))
      (mwKH G.hme G.heM' G.hD' GG hG RW hRW hRXW γb) := by
  have hP := (G.famTransport_lwU hG hRW (c := ccube) (β := β) hγ hρd
    (G.famTransport_gws hG hρd _ hRW)).mono_dom
    (𝔔₀ := QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β) fun q r _ h => h.2
  exact G.famTransport_trip3 hP (G.famTransport_luQs _ RW)
    (G.famTransport_mwM hG hRW hRXW γb hγ hρd hsm hsm' hRX hs hs')

/-- **`eq:walk-locality` for the family of `lem:minimiser-walks`(ii)** on `𝔔_Y`. -/
theorem famTransport_mwH0 (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX)
        (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW (mwωYB G.hD RW hRW) q =>
        Aterm G.hD hG γb (mwKYB G.hme G.heM G.hD GG hG RW hRW) ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX)
        (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW (mwωYB G.hD' RW hRW) (G.cm q) =>
        Aterm G.hD' hG γb (mwKYB G.hme G.heM' G.hD' GG hG RW hRW) ι'.1 Φ') :
    FamTransport G.τ G.hk G.transportD (G.τ.transportF1 (N := N) G.X)
      (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX) (fun ω => ω.X) (fun ω => ω.X)
      (trip3W (mwωGr G.hD RW hRW) (walkZ G.hD RW) (mwωY G.hD RW hRW hRXW))
      (mwKH0 G.hme G.heM G.hD GG hG RW hRW hRXW γb)
      (trip3W (mwωGr G.hD' RW hRW) (walkZ G.hD' RW) (mwωY G.hD' RW hRW hRXW))
      (mwKH0 G.hme G.heM' G.hD' GG hG RW hRW hRXW γb) := by
  have hg := (G.famTransport_gws hG hρd (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX)
    two_le_two_nat).lift hRW
  have hr := G.famTransport_reset hg (fun _ _ h => admissible_reset (QY_reset ccube cE RX) h)
  exact G.famTransport_trip3 hr (G.famTransport_luQs _ RW)
    (G.famTransport_mwY hG hRW hRXW γb hρd (QY_reset ccube cE RX) hsm hsm' hRX hs hs')

/-- **`eq:walk-locality` for the family of `lem:minimiser-walks`(iii)** on `𝔔_X`. -/
theorem famTransport_mwT (hγ : 0 < γ) (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX)
        (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW (mwωYB G.hD RW hRW) q =>
        Aterm G.hD hG γb (mwKYB G.hme G.heM G.hD GG hG RW hRW) ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX)
        (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW (mwωYB G.hD' RW hRW) (G.cm q) =>
        Aterm G.hD' hG γb (mwKYB G.hme G.heM' G.hD' GG hG RW hRW) ι'.1 Φ') :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) G.transportD
      (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β) (fun ω => ω.X) (fun ω => ω.X)
      (trip3W (mwωM G.hD RW hRW hRXW) (walkZ G.hD RW) (mwωW G.hD RW hRW))
      (mwKT G.hme G.heM G.hD GG hG RW hRW hRXW γb)
      (trip3W (mwωM G.hD' RW hRW hRXW) (walkZ G.hD' RW) (mwωW G.hD' RW hRW))
      (mwKT G.hme G.heM' G.hD' GG hG RW hRW hRXW γb) := by
  have hW := (G.famTransport_lwU hG hRW (c := ccube) (β := β) hγ hρd
    (G.famTransport_dw hG hρd _ hRW)).mono_dom
    (𝔔₀ := QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β) fun q r _ h => h.2
  exact G.famTransport_trip3 (G.famTransport_mwM hG hRW hRXW γb hγ hρd hsm hsm' hRX hs hs')
    (G.famTransport_luQ _ RW) hW

end WGrid

end GridMaps
end CoreLean
