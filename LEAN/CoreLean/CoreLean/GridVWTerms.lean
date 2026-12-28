module

public import CoreLean.VW4f2a
public import CoreLean.GridVWOne
public import CoreLean.GridRDtrans

@[expose] public section

/-! # The one-cube terms of `lem:vertex-walks` under grid maps

The terms of one cube of `lem:vertex-walks` are local expressions of the quadruple and of `h_□²λ` (or `h_□²A`): `𝓜_□`
(`MopL`), `𝒩'_□` (`NpL`), `ℒ^{0,λ}_□`, `ℒ^{μ,λ}_□` (`L0LL`, `LmuLL`), `ℒ^{0,A}_□`, `ℒ^{μ,A}_□` (`L0AL`, `LmuAL`),
`𝒞_□` (`CopL`), `𝒮_□` (`SdivL`). Each of them, at a good cube with `CubeOK` and quadruples related by the grid map on
`□̃⁹`, commutes with the transports on `X`: the expressions read their arguments on the boxes of the radius `3` and vanish
at `λ = 0` (`hh_transport`, `hhA_transport`, from the agreement on boxes of `GridBox`).
* `hhL_box`, `hhL_box0`, `WGrid.hh_transport`, `WGrid.hhA_transport`;
* `WGrid.L0LL_transport`, `WGrid.LmuLL_transport`, `WGrid.L0AL_transport`, `WGrid.LmuAL_transport`,
  `WGrid.MopL_transport`, `WGrid.NpL_transport`, `WGrid.CopL_transport`, `WGrid.SdivL_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge LatticePaths Complex

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma BoxAgree.refl {α : Type*} {n : ℕ} {f : Site n → α} {z : Site n} {R : ℕ} : BoxAgree 1 f f z z R := fun _ _ => rfl

/-- **`h_□²λ` agrees on the boxes** on which `h_□` and `λ` agree. -/
lemma hhL_box [NeZero N] {S S' : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {hM' : 12 ≤ S'.L ^ S'.mM}
    {hR' : 12 * S'.L ≤ S'.R} {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    {ΩD' : Set (Tor (ellT S'.L S'.mT))} (hD' : GridDirichlet S' hM' hR' ΩD') (q : Cube S hM hR) (q' : Cube S' hM' hR')
    {σ : Equiv.Perm (Fin 4)} {z : Site (SequenceAverages.N0 S)} {z' : Site (SequenceAverages.N0 S')} {R : ℕ}
    (hh : BoxAgree σ (hWDir S hM hR hD q) (hWDir S' hM' hR' hD' q') z z' R)
    {l : Site (SequenceAverages.N0 S) → Mat} {l' : Site (SequenceAverages.N0 S') → Mat} (hl : BoxAgree σ l l' z z' R) :
    BoxAgree σ (hhL hD q l) (hhL hD' q' l') z z' R := by
  have h := hh.map₂ (fun (t : ℝ) (p : ℝ × Mat) => ((t : ℂ)) • (((p.1 : ℂ)) • p.2)) (hh.map₂ Prod.mk hl)
  exact h.of_eq (funext fun _ => rfl) (funext fun _ => rfl)

/-- `h_□²λ` vanishes on the boxes on which `h_□` vanishes. -/
lemma hhL_box0 [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (q : Cube S hM hR)
    {z : Site (SequenceAverages.N0 S)} {R : ℕ}
    (h0 : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → hWDir S hM hR hD q (ofs z v) = 0)
    (l : Site (SequenceAverages.N0 S) → Mat) :
    BoxAgree 1 (hhL hD q l) (0 : Site (SequenceAverages.N0 S) → Mat) z z R := fun v hv => by
  show (0 : Mat) = ((hWDir S hM hR hD q (ofs z v) : ℝ) : ℂ) • (((hWDir S hM hR hD q (ofs z v) : ℝ) : ℂ) • l (ofs z v))
  rw [h0 v hv]
  simp

lemma k0V_zero {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n)
    (x : Site n) : k0V a U 0 0 K ψ p x = 0 := by
  have := k0V_smul a U K ψ p 0 0 0 x
  simpa using this

lemma kV_zero {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n)
    (μ : Fin 4) (x : Site n) : kV a U 0 0 K ψ p μ x = 0 := by
  have := kV_smul a U K ψ p 0 0 0 μ x
  simpa using this

lemma mTilde_zero {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (K : Form2 N n) (ψ : Form0 N n) (p J : Form1 N n) :
    mTilde a U K ψ p J 0 = 0 := by
  have := mTilde_smul a U K ψ p J 0 0
  simpa using this

namespace WGrid

variable (G : WGrid)

/-- The components of the transport of a source in the directions `σ(μ), σ(ν)`. -/
lemma transportSrc_fst (s : Form2 N (SequenceAverages.N0 G.T) × (Site (SequenceAverages.N0 G.T) → Mat) ×
    Form1 N (SequenceAverages.N0 G.T)) (μ ν : Fin 4) :
    (G.τ.transportSrc G.X s).1 (G.τ.σ μ) (G.τ.σ ν) = G.τ.transportL G.X (s.1 μ ν) := by
  show G.τ.transportL G.X (s.1 (G.τ.σ.symm (G.τ.σ μ)) (G.τ.σ.symm (G.τ.σ ν))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma transportSrc_snd (s : Form2 N (SequenceAverages.N0 G.T) × (Site (SequenceAverages.N0 G.T) → Mat) ×
    Form1 N (SequenceAverages.N0 G.T)) (μ : Fin 4) :
    (G.τ.transportSrc G.X s).2.2 (G.τ.σ μ) = G.τ.transportL G.X (s.2.2 μ) := by
  show G.τ.transportL G.X (s.2.2 (G.τ.σ.symm (G.τ.σ μ))) = _
  rw [Equiv.symm_apply_apply]

lemma aC_eq : PairConcrete.aC G.T' = PairConcrete.aC G.T := G.a0_eq

/-- **A local expression of `h_□²λ` commutes with the transports on `X`**: `F` and `F'` read `λ` on the boxes of the
radius `5`, vanish where it does, and agree at matching sites near the cube on agreeing arguments. -/
theorem hh_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (F : (Site (SequenceAverages.N0 G.T) → Mat) → Site (SequenceAverages.N0 G.T) → Mat)
    (F' : (Site (SequenceAverages.N0 G.T') → Mat) → Site (SequenceAverages.N0 G.T') → Mat)
    (hF0 : ∀ z l, BoxAgree 1 l (0 : Site (SequenceAverages.N0 G.T) → Mat) z z 5 → F l z = 0)
    (hF0' : ∀ y l', BoxAgree 1 l' (0 : Site (SequenceAverages.N0 G.T') → Mat) y y 5 → F' l' y = 0)
    (hpt : ∀ z, (∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 5) → ∀ l l',
      BoxAgree G.τ.σ l l' z (G.τ.map z) 5 → F' l' (G.τ.map z) = F l z)
    (u : Site (SequenceAverages.N0 G.T) → Mat) :
    F' (hhL G.hD' (G.cm q) (G.τ.transportL G.X u)) = G.τ.transportL G.X (F (hhL G.hD q u)) := by
  have hP := G.P12 q.1
  refine G.pt_transport hq (s := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 5) (by omega) _ _ (fun z hz => ?_)
    (fun y hy => ?_) (fun z hz => hpt z hz _ _ (hhL_box _ _ _ _ (G.hW_box hq hz) (G.tr_box hq hz u)))
  · by_contra hn
    refine hz (hF0 z _ (hhL_box0 _ _ (fun v hv => ?_) u))
    by_contra hw
    exact hn (G.near_of_h hq (fun i => by exact_mod_cast hv i) hw)
  · by_contra hn
    refine hy (hF0' y _ (hhL_box0 _ _ (fun v hv => ?_) _))
    by_contra hw
    exact hn (G.img_of_h' hq (fun i => by exact_mod_cast hv i) hw)

/-- **A local expression of `h_□²A` commutes with the transports on `X`.** -/
theorem hhA_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (F : Form1 N (SequenceAverages.N0 G.T) → Site (SequenceAverages.N0 G.T) → Mat)
    (F' : Form1 N (SequenceAverages.N0 G.T') → Site (SequenceAverages.N0 G.T') → Mat)
    (hF0 : ∀ z B, (∀ ν, BoxAgree 1 (B ν) (0 : Site (SequenceAverages.N0 G.T) → Mat) z z 5) → F B z = 0)
    (hF0' : ∀ y B', (∀ ν, BoxAgree 1 (B' ν) (0 : Site (SequenceAverages.N0 G.T') → Mat) y y 5) → F' B' y = 0)
    (hpt : ∀ z, (∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 5) → ∀ B B',
      (∀ ν, BoxAgree G.τ.σ (B ν) (B' (G.τ.σ ν)) z (G.τ.map z) 5) → F' B' (G.τ.map z) = F B z)
    (A : Form1 N (SequenceAverages.N0 G.T)) :
    F' (hhA G.hD' (G.cm q) (G.τ.transportF1 G.X A)) = G.τ.transportL G.X (F (hhA G.hD q A)) := by
  have hP := G.P12 q.1
  refine G.pt_transport hq (s := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 5) (by omega) _ _ (fun z hz => ?_)
    (fun y hy => ?_)
    (fun z hz => hpt z hz _ _ fun ν => (hhL_box _ _ _ _ (G.hW_box hq hz) (G.tr_box hq hz (A ν))).of_eq rfl
      (congrArg (hhL G.hD' (G.cm q)) (GridMap.transportF1_apply G.τ G.X A ν)))
  · by_contra hn
    refine hz (hF0 z _ fun ν => hhL_box0 _ _ (fun v hv => ?_) (A ν))
    by_contra hw
    exact hn (G.near_of_h hq (fun i => by exact_mod_cast hv i) hw)
  · by_contra hn
    refine hy (hF0' y _ fun ν => hhL_box0 _ _ (fun v hv => ?_) _)
    by_contra hw
    exact hn (G.img_of_h' hq (fun i => by exact_mod_cast hv i) hw)

variable [NeZero N] {Φ : Quad G.T N} {Φ' : Quad G.T' N} {q : Cube G.T G.hM G.hR}

/-- **`ℒ^{0,λ}_□ = ½k₀(0, h_□²λ)` under the transports.** -/
theorem L0LL_transport (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (hE : G.τ.QuadCorr (enl q 9) Φ Φ') (u : Site (SequenceAverages.N0 G.T) → Mat) :
    L0LL G.hD' (G.cm q) Φ' (G.τ.transportL G.X u) = G.τ.transportL G.X (L0LL G.hD q Φ u) := by
  refine G.hh_transport hq (fun l => (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T) Φ.U 0 l Φ.K Φ.ψ Φ.p)
    (fun l => (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T') Φ'.U 0 l Φ'.K Φ'.ψ Φ'.p)
    (fun z l hl => ?_) (fun y l hl => ?_) (fun z hz l l' hl => ?_) u
  · show (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T) Φ.U 0 l Φ.K Φ.ψ Φ.p z = 0
    rw [← (BoxAgree.k0V (PairConcrete.aC G.T) (R := 0) (M := 5) (by norm_num) (fun μ => BoxAgree.refl)
      (fun μ => BoxAgree.refl) hl (fun μ ν => BoxAgree.refl) BoxAgree.refl (fun μ => BoxAgree.refl)).pt,
      k0V_zero, smul_zero]
  · show (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T') Φ'.U 0 l Φ'.K Φ'.ψ Φ'.p y = 0
    rw [← (BoxAgree.k0V (PairConcrete.aC G.T') (R := 0) (M := 5) (by norm_num) (fun μ => BoxAgree.refl)
      (fun μ => BoxAgree.refl) hl (fun μ ν => BoxAgree.refl) BoxAgree.refl (fun μ => BoxAgree.refl)).pt,
      k0V_zero, smul_zero]
  · obtain ⟨hU, hK, hψ, hp⟩ := G.quad_box hq hg hE hz
    show (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T') Φ'.U 0 l' Φ'.K Φ'.ψ Φ'.p (G.τ.map z) =
      (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T) Φ.U 0 l Φ.K Φ.ψ Φ.p z
    rw [G.aC_eq, (BoxAgree.k0V (PairConcrete.aC G.T) (R := 0) (A := 0) (A' := 0) (by norm_num) hU (fun μ _ _ => rfl) hl hK hψ hp).pt]

/-- **`ℒ^{μ,λ}_□ = ½k_μ(0, h_□²λ)` under the transports.** -/
theorem LmuLL_transport (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (hE : G.τ.QuadCorr (enl q 9) Φ Φ') (μ : Fin 4)
    (u : Site (SequenceAverages.N0 G.T) → Mat) :
    LmuLL G.hD' (G.cm q) Φ' (G.τ.σ μ) (G.τ.transportL G.X u) = G.τ.transportL G.X (LmuLL G.hD q Φ μ u) := by
  refine G.hh_transport hq (fun l => (1 / 2 : ℂ) • kV (PairConcrete.aC G.T) Φ.U 0 l Φ.K Φ.ψ Φ.p μ)
    (fun l => (1 / 2 : ℂ) • kV (PairConcrete.aC G.T') Φ'.U 0 l Φ'.K Φ'.ψ Φ'.p (G.τ.σ μ))
    (fun z l hl => ?_) (fun y l hl => ?_) (fun z hz l l' hl => ?_) u
  · show (1 / 2 : ℂ) • kV (PairConcrete.aC G.T) Φ.U 0 l Φ.K Φ.ψ Φ.p μ z = 0
    rw [← (BoxAgree.kV (PairConcrete.aC G.T) (R := 0) (M := 5) (by norm_num) (fun μ => BoxAgree.refl)
      (fun μ => BoxAgree.refl) hl (fun μ ν => BoxAgree.refl) BoxAgree.refl (fun μ => BoxAgree.refl) _).pt,
      kV_zero, smul_zero]
  · show (1 / 2 : ℂ) • kV (PairConcrete.aC G.T') Φ'.U 0 l Φ'.K Φ'.ψ Φ'.p (G.τ.σ μ) y = 0
    rw [← (BoxAgree.kV (PairConcrete.aC G.T') (R := 0) (M := 5) (by norm_num) (fun μ => BoxAgree.refl)
      (fun μ => BoxAgree.refl) hl (fun μ ν => BoxAgree.refl) BoxAgree.refl (fun μ => BoxAgree.refl) _).pt,
      kV_zero, smul_zero]
  · obtain ⟨hU, hK, hψ, hp⟩ := G.quad_box hq hg hE hz
    show (1 / 2 : ℂ) • kV (PairConcrete.aC G.T') Φ'.U 0 l' Φ'.K Φ'.ψ Φ'.p (G.τ.σ μ) (G.τ.map z) =
      (1 / 2 : ℂ) • kV (PairConcrete.aC G.T) Φ.U 0 l Φ.K Φ.ψ Φ.p μ z
    rw [G.aC_eq, (BoxAgree.kV (PairConcrete.aC G.T) (R := 0) (A := 0) (A' := 0) (by norm_num) hU (fun μ _ _ => rfl) hl hK hψ hp μ).pt]

/-- **`ℒ^{0,A}_□ = ½k₀(h_□²A, 0)` under the transports.** -/
theorem L0AL_transport (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (hE : G.τ.QuadCorr (enl q 9) Φ Φ') (A : Form1 N (SequenceAverages.N0 G.T)) :
    L0AL G.hD' (G.cm q) Φ' (G.τ.transportF1 G.X A) = G.τ.transportL G.X (L0AL G.hD q Φ A) := by
  refine G.hhA_transport hq (fun B => (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T) Φ.U B 0 Φ.K Φ.ψ Φ.p)
    (fun B => (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T') Φ'.U B 0 Φ'.K Φ'.ψ Φ'.p)
    (fun z B hB => ?_) (fun y B hB => ?_) (fun z hz B B' hB => ?_) A
  · show (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T) Φ.U B 0 Φ.K Φ.ψ Φ.p z = 0
    rw [← (BoxAgree.k0V (PairConcrete.aC G.T) (R := 0) (M := 5) (A' := 0) (by norm_num) (fun μ => BoxAgree.refl)
      hB BoxAgree.refl (fun μ ν => BoxAgree.refl) BoxAgree.refl (fun μ => BoxAgree.refl)).pt,
      k0V_zero, smul_zero]
  · show (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T') Φ'.U B 0 Φ'.K Φ'.ψ Φ'.p y = 0
    rw [← (BoxAgree.k0V (PairConcrete.aC G.T') (R := 0) (M := 5) (A' := 0) (by norm_num) (fun μ => BoxAgree.refl)
      hB BoxAgree.refl (fun μ ν => BoxAgree.refl) BoxAgree.refl (fun μ => BoxAgree.refl)).pt,
      k0V_zero, smul_zero]
  · obtain ⟨hU, hK, hψ, hp⟩ := G.quad_box hq hg hE hz
    show (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T') Φ'.U B' 0 Φ'.K Φ'.ψ Φ'.p (G.τ.map z) =
      (1 / 2 : ℂ) • k0V (PairConcrete.aC G.T) Φ.U B 0 Φ.K Φ.ψ Φ.p z
    rw [G.aC_eq, (BoxAgree.k0V (PairConcrete.aC G.T) (R := 0) (l := 0) (l' := 0) (by norm_num) hU hB (fun _ _ => rfl) hK hψ hp).pt]

/-- **`ℒ^{μ,A}_□ = ½k_μ(h_□²A, 0)` under the transports.** -/
theorem LmuAL_transport (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (hE : G.τ.QuadCorr (enl q 9) Φ Φ') (μ : Fin 4)
    (A : Form1 N (SequenceAverages.N0 G.T)) :
    LmuAL G.hD' (G.cm q) Φ' (G.τ.σ μ) (G.τ.transportF1 G.X A) = G.τ.transportL G.X (LmuAL G.hD q Φ μ A) := by
  refine G.hhA_transport hq (fun B => (1 / 2 : ℂ) • kV (PairConcrete.aC G.T) Φ.U B 0 Φ.K Φ.ψ Φ.p μ)
    (fun B => (1 / 2 : ℂ) • kV (PairConcrete.aC G.T') Φ'.U B 0 Φ'.K Φ'.ψ Φ'.p (G.τ.σ μ))
    (fun z B hB => ?_) (fun y B hB => ?_) (fun z hz B B' hB => ?_) A
  · show (1 / 2 : ℂ) • kV (PairConcrete.aC G.T) Φ.U B 0 Φ.K Φ.ψ Φ.p μ z = 0
    rw [← (BoxAgree.kV (PairConcrete.aC G.T) (R := 0) (M := 5) (A' := 0) (by norm_num) (fun μ => BoxAgree.refl)
      hB BoxAgree.refl (fun μ ν => BoxAgree.refl) BoxAgree.refl (fun μ => BoxAgree.refl) _).pt,
      kV_zero, smul_zero]
  · show (1 / 2 : ℂ) • kV (PairConcrete.aC G.T') Φ'.U B 0 Φ'.K Φ'.ψ Φ'.p (G.τ.σ μ) y = 0
    rw [← (BoxAgree.kV (PairConcrete.aC G.T') (R := 0) (M := 5) (A' := 0) (by norm_num) (fun μ => BoxAgree.refl)
      hB BoxAgree.refl (fun μ ν => BoxAgree.refl) BoxAgree.refl (fun μ => BoxAgree.refl) _).pt,
      kV_zero, smul_zero]
  · obtain ⟨hU, hK, hψ, hp⟩ := G.quad_box hq hg hE hz
    show (1 / 2 : ℂ) • kV (PairConcrete.aC G.T') Φ'.U B' 0 Φ'.K Φ'.ψ Φ'.p (G.τ.σ μ) (G.τ.map z) =
      (1 / 2 : ℂ) • kV (PairConcrete.aC G.T) Φ.U B 0 Φ.K Φ.ψ Φ.p μ z
    rw [G.aC_eq, (BoxAgree.kV (PairConcrete.aC G.T) (R := 0) (l := 0) (l' := 0) (by norm_num) hU hB (fun _ _ => rfl) hK hψ hp μ).pt]

/-- **`𝓜_□λ = (i[K, h_□²λ], i[ψ, h_□²λ], ½m̃(h_□²λ))` under the transports.** -/
theorem MopL_transport (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (hE : G.τ.QuadCorr (enl q 9) Φ Φ') (u : Site (SequenceAverages.N0 G.T) → Mat) :
    MopL G.hD' (G.cm q) Φ' (G.τ.transportL G.X u) = G.τ.transportSrc G.X (MopL G.hD q Φ u) := by
  refine Prod.ext (funext fun μ' => funext fun ν' => ?_) (Prod.ext ?_ (funext fun μ' => ?_))
  · obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
    refine Eq.trans ?_ (G.transportSrc_fst _ μ ν).symm
    refine G.hh_transport hq (fun l x => I • brk (Φ.K μ ν x) (l x)) (fun l x => I • brk (Φ'.K (G.τ.σ μ) (G.τ.σ ν) x) (l x))
      (fun z l hl => ?_) (fun y l hl => ?_) (fun z hz l l' hl => ?_) u
    · show I • brk (Φ.K μ ν z) (l z) = 0
      rw [← hl.pt]
      simp [brk]
    · show I • brk (Φ'.K (G.τ.σ μ) (G.τ.σ ν) y) (l y) = 0
      rw [← hl.pt]
      simp [brk]
    · obtain ⟨-, hK, -, -⟩ := G.quad_box hq hg hE hz
      show I • brk (Φ'.K (G.τ.σ μ) (G.τ.σ ν) (G.τ.map z)) (l' (G.τ.map z)) = I • brk (Φ.K μ ν z) (l z)
      rw [(hK μ ν).pt, hl.pt]
  · refine G.hh_transport hq (fun l x => I • brk (Φ.ψ x) (l x)) (fun l x => I • brk (Φ'.ψ x) (l x))
      (fun z l hl => ?_) (fun y l hl => ?_) (fun z hz l l' hl => ?_) u
    · show I • brk (Φ.ψ z) (l z) = 0
      rw [← hl.pt]
      simp [brk]
    · show I • brk (Φ'.ψ y) (l y) = 0
      rw [← hl.pt]
      simp [brk]
    · obtain ⟨-, -, hψ, -⟩ := G.quad_box hq hg hE hz
      show I • brk (Φ'.ψ (G.τ.map z)) (l' (G.τ.map z)) = I • brk (Φ.ψ z) (l z)
      rw [hψ.pt, hl.pt]
  · obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    refine Eq.trans ?_ (G.transportSrc_snd _ μ).symm
    refine G.hh_transport hq
      (fun l => ((1 / 2 : ℂ) • mTilde (PairConcrete.aC G.T) Φ.U Φ.K Φ.ψ Φ.p Φ.J l) μ)
      (fun l => ((1 / 2 : ℂ) • mTilde (PairConcrete.aC G.T') Φ'.U Φ'.K Φ'.ψ Φ'.p Φ'.J l) (G.τ.σ μ))
      (fun z l hl => ?_) (fun y l hl => ?_) (fun z hz l l' hl => ?_) u
    · show (1 / 2 : ℂ) • mTilde (PairConcrete.aC G.T) Φ.U Φ.K Φ.ψ Φ.p Φ.J l μ z = 0
      rw [← (BoxAgree.mTilde (PairConcrete.aC G.T) (R := 0) (M := 5) (by norm_num) (fun _ => BoxAgree.refl)
        (fun _ _ => BoxAgree.refl) BoxAgree.refl (fun _ => BoxAgree.refl) (fun _ => BoxAgree.refl)
        (hl.mono (by norm_num)) _).pt, mTilde_zero]
      simp
    · show (1 / 2 : ℂ) • mTilde (PairConcrete.aC G.T') Φ'.U Φ'.K Φ'.ψ Φ'.p Φ'.J l (G.τ.σ μ) y = 0
      rw [← (BoxAgree.mTilde (PairConcrete.aC G.T') (R := 0) (M := 5) (by norm_num) (fun _ => BoxAgree.refl)
        (fun _ _ => BoxAgree.refl) BoxAgree.refl (fun _ => BoxAgree.refl) (fun _ => BoxAgree.refl)
        (hl.mono (by norm_num)) _).pt, mTilde_zero]
      simp
    · obtain ⟨hU, hK, hψ, hp⟩ := G.quad_box hq hg hE hz
      have hK1 : ∀ μ ν, BoxAgree G.τ.σ (Φ.K μ ν) (Φ'.K (G.τ.σ μ) (G.τ.σ ν)) z (G.τ.map z) (0 + 1) := fun μ ν => (hK μ ν).mono (by norm_num)
      have hψ1 : BoxAgree G.τ.σ Φ.ψ Φ'.ψ z (G.τ.map z) (0 + 1) := hψ.mono (by norm_num)
      have hp0 : ∀ μ, BoxAgree G.τ.σ (Φ.p μ) (Φ'.p (G.τ.σ μ)) z (G.τ.map z) 0 := fun μ => (hp μ).mono (by norm_num)
      show (1 / 2 : ℂ) • mTilde (PairConcrete.aC G.T') Φ'.U Φ'.K Φ'.ψ Φ'.p
          (Ds2 (PairConcrete.aC G.T') Φ'.U Φ'.K + D0 (PairConcrete.aC G.T') Φ'.U Φ'.ψ + Φ'.p) l' (G.τ.σ μ) (G.τ.map z) =
        (1 / 2 : ℂ) • mTilde (PairConcrete.aC G.T) Φ.U Φ.K Φ.ψ Φ.p
          (Ds2 (PairConcrete.aC G.T) Φ.U Φ.K + D0 (PairConcrete.aC G.T) Φ.U Φ.ψ + Φ.p) l μ z
      rw [G.aC_eq, (BoxAgree.mTilde (PairConcrete.aC G.T) (R := 0) (by norm_num) hU hK1 hψ1 hp0
        (fun κ => BoxAgree.jsrc (PairConcrete.aC G.T) (R := 0) (by norm_num) hU hK1 hψ1 hp0 κ)
        (hl.mono (by norm_num)) μ).pt]

/-- **`𝒩'_□λ = (0, π(c[ψ, h_□²λ]), 0)` under the transports.** -/
theorem NpL_transport {GG : GaugeGroup N} (hG : GG.LieInput) (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (hE : G.τ.QuadCorr (enl q 9) Φ Φ') (c : ℂ)
    (u : Site (SequenceAverages.N0 G.T) → Mat) :
    NpL hG G.hD' (G.cm q) Φ' c (G.τ.transportL G.X u) = G.τ.transportSrc G.X (NpL hG G.hD q Φ c u) := by
  refine Prod.ext (funext fun μ => funext fun ν => ?_) (Prod.ext ?_ (funext fun μ => ?_))
  · show (0 : Site (SequenceAverages.N0 G.T') → Mat) = G.τ.transportL G.X 0
    rw [map_zero]
  · refine G.hh_transport hq (fun l x => piProj hG (c • brk (Φ.ψ x) (l x)))
      (fun l x => piProj hG (c • brk (Φ'.ψ x) (l x))) (fun z l hl => ?_) (fun y l hl => ?_)
      (fun z hz l l' hl => ?_) u
    · show piProj hG (c • brk (Φ.ψ z) (l z)) = 0
      rw [← hl.pt]
      simp [brk, piProj_zero]
    · show piProj hG (c • brk (Φ'.ψ y) (l y)) = 0
      rw [← hl.pt]
      simp [brk, piProj_zero]
    · obtain ⟨-, -, hψ, -⟩ := G.quad_box hq hg hE hz
      show piProj hG (c • brk (Φ'.ψ (G.τ.map z)) (l' (G.τ.map z))) = piProj hG (c • brk (Φ.ψ z) (l z))
      rw [hψ.pt, hl.pt]
  · show (0 : Site (SequenceAverages.N0 G.T') → Mat) = G.τ.transportL G.X 0
    rw [map_zero]

/-- **`𝒞_□u = (0, h_□²u, 0)` under the transports.** -/
theorem CopL_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hq : G.CubeOK U U' q) (u : Site (SequenceAverages.N0 G.T) → Mat) :
    CopL (N := N) G.hD' (G.cm q) (G.τ.transportL G.X u) = G.τ.transportSrc G.X (CopL (N := N) G.hD q u) := by
  refine Prod.ext (funext fun μ => funext fun ν => ?_) (Prod.ext ?_ (funext fun μ => ?_))
  · show (0 : Site (SequenceAverages.N0 G.T') → Mat) = G.τ.transportL G.X 0
    rw [map_zero]
  · refine G.hh_transport hq (fun l => l) (fun l => l) (fun z l hl => ?_) (fun y l hl => ?_)
      (fun z hz l l' hl => hl.pt) u
    · rw [← hl.pt]
      rfl
    · rw [← hl.pt]
      rfl
  · show (0 : Site (SequenceAverages.N0 G.T') → Mat) = G.τ.transportL G.X 0
    rw [map_zero]

/-- **`𝒮_□(K', ψ', p') = h_□²ψ'` under the transports.** -/
theorem SdivL_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hq : G.CubeOK U U' q)
    (s : Form2 N (SequenceAverages.N0 G.T) × (Site (SequenceAverages.N0 G.T) → Mat) × Form1 N (SequenceAverages.N0 G.T)) :
    SdivL (N := N) G.hD' (G.cm q) (G.τ.transportSrc G.X s) = G.τ.transportL G.X (SdivL (N := N) G.hD q s) :=
  G.h2_transport hq s.2.1

end WGrid

end GridMaps
end CoreLean
