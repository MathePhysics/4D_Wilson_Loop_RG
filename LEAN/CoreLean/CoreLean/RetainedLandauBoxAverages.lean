module

public import CoreLean.RetainedAdmissibleReal
public import CoreLean.RetainedLandauConstraintIdentity
public import CoreLean.RetainedAxialRepresentative

@[expose] public section

/-! Uniform averaging bounds for the field extended from a box. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage
open AxialStraightLattice LevelsBridge BlockFormDirichlet.LayerBump SFBounds
open LatticeKappa LatticePaths RegularAverages BoxGeometry AxialReference RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "FineN" => SequenceAverages.N0
local notation "Cfg[" S "]" => Config N (FineN S)
local notation "Forms[" S "]" => Form1 N (FineN S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Lreal[" h "]" => (((2 * h + 1 : ℕ) : ℝ))

omit [NeZero N] in
theorem averaged_oneC (S : SeqDom) (j : ℕ) : averaged S (oneC : Cfg[S]) j = oneC :=
  mpow_oneC (hS S) S.mT S.k j
-- Use the retained chart at the chosen bond, with base field 1.
/-- The moved averages are real and remain uniformly close to 1 at every scale
where the scaled fine generator is small. -/
theorem retained_box_average_near_one (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ (A : Forms[S]), (∀ μ x, A μ x ∈ G.lie) →
    ∀ n ≤ S.k, ∀ t : ℝ, 0 ≤ t → t ≤ ρ →
      (∀ μ x, ‖A μ x‖ ≤ t * ((S.L : ℝ) ^ n)⁻¹) →
      ∀ d (y : Level[S,n]),
        let W := averaged S (AverageHolo.moveC oneC A) n d y
        W ∈ G.carrier ∧ ‖(W : Mat) - 1‖ ≤ C * t := by
  obtain ⟨ρc, C₁, hρc, hC₁, hChart⟩ := admissibleFactorData_quantitative_chart G hGc h hh
  obtain ⟨ρr, hρr, hReal⟩ := gchainV_real_of_local_chart G hGc h hh
  let ρ := min ρc (min (ρr / 2) (min (1 / 64) (1 / (32 * (C₁ + 1)))))
  refine ⟨ρ, 8 * (2 * C₁ + 2), lt_min hρc (lt_min (by positivity) (lt_min (by norm_num) (by positivity))),
    by positivity, ?_⟩
  intro S hEq hSize A hA n hn t ht htρ hNorm d y
  let p := levelPoint S n y
  let z := crd S 0 p
  have hp : p ∈ S.TL n := levelPoint_mem_lattice S hn y
  have hFine : S.ef z = p := ef_crd0 S (T_zero_of_mem S hp)
  have hLat : Blocks.InLat S.L n z :=
    (inLat_iff S.Lpos (SequenceAverages.N0_eq S) z).2 (by change S.ef z ∈ S.TL n; rwa [hFine])
  let c := c0Of S hLat
  let base := baseOf (hS S) S.mT S.k c n
  have hBase : base n = y := by
    have H := (crd_ef S hn hLat).symm
    rw [hFine] at H
    exact H.trans (levelCoordinates S hn y)
  have hImg : img (hS S) (base n) n 0 = y := by
    rw [img, show qt (hS S) n 0 = 0 by funext i; simp [qt], ofs_zero]
    exact hBase
  let U₀ := (oneC : Cfg[S])
  let U := AverageHolo.moveC U₀ A
  let V := VBchain (hS S) S.mT S.k G U₀
  let F := admissibleFactorData S .mean U₀ U n
  let X := BchainV (hS S) S.mT S.k V A n
  have hU₀ : IsGField G U₀ := fun _ _ => G.carrier.one_mem
  have hLn : Lreal[hS S] = (S.L : ℝ) := by exact_mod_cast (L_eq S).symm
  obtain ⟨hLevels, hFactors⟩ := hChart S hEq U₀ hU₀ n hn d c 0 t (fun l _ => hSize l) le_rfl
    hρc.le ht (htρ.trans (min_le_left _ _))
    (fun μ ν x _ _ _ _ _ => by simp [U₀, plaq_oneC, CoreLean.SupportCont.hs_zero]) A
    (fun μ x _ => by rw [hLn]; exact hNorm μ _)
  have htR : 2 * t ≤ ρr := by
    have H := htρ.trans ((min_le_right _ _).trans (min_le_left _ _) : ρ ≤ ρr / 2)
    linarith
  have hV := VBchain_mem (hS S) S.mT S.k G hGc U₀ hU₀
  subst h
  have hLie := hReal S.mT S.k n hn d c (fun l _ => hSize l) V hV A hA
  have hInv (l : ℕ) : (Lreal[hS S] ^ (n - l))⁻¹ ≤ 1 := by
    rw [hLn]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.Lpos))
  have hRealLevels := hLie (fun l hl ρ x hx μ ν v hv =>
      (hLevels.2.1 l hl ρ x hx μ ν v hv).trans (by simp [hρr.le]))
    (fun l hl ρ x hx => (hLevels.2.2.1 l hl.le ρ x hx).trans
      ((mul_le_mul_of_nonneg_left (hInv l) (by positivity : 0 ≤ 2 * t)).trans
        (by simpa only [mul_one] using htR))) n le_rfl
  let e : Fin 4 → ℤ := 0 + Lz (hS S) ^ n • Pi.single d 1
  have hRB := RB_top S n d
  have he : img (hS S) (base n) n e = y + unit _ d := by
    rw [← hImg, show e = 0 + Lz (hS S) ^ n • Pi.single d 1 from rfl]
    exact (img_unit (base n) hRB.1 d).symm
  have hG₀ := hRealLevels.2 0 hRB.1 hRB.2.1
  have hG₁ := hRealLevels.2 e (lat_add_smul hRB.1 _) hRB.2.2
  have hB := hRealLevels.1 d 0 hRB
  rw [← (hLevels.2.2.2 n le_rfl 0 hRB.1 hRB.2.1), hImg] at hG₀
  rw [← (hLevels.2.2.2 n le_rfl e (lat_add_smul hRB.1 _) hRB.2.2), he] at hG₁
  change X d (img (hS S) (base n) n 0) ∈ G.lie at hB
  rw [hImg] at hB
  have hF := (hLevels.1 n le_rfl d 0 hRB).2
  have hRef := (hLevels.1 n le_rfl d 0 hRB).1
  rw [hImg, show averaged S U₀ n = oneC from averaged_oneC S n] at hRef
  rw [hImg] at hF
  change F.1 d y = AverageHolo.moveC (V n) X d y at hF
  have hW : averaged S U n d y = ((AverageHolo.moveC (V n) X).gauge F.2) d y := by
    rw [averaged_eq_gauge_factorData S .mean U₀ U n hn]
    change (F.1.gauge F.2) d y = _
    simp only [Config.gauge, hF]
  refine ⟨?_, ?_⟩
  · rw [hW, Config.gauge, AverageHolo.moveC]
    exact G.carrier.mul_mem (G.carrier.mul_mem hG₀ (G.carrier.mul_mem (exp_mem_of_lie G hB) (hV n d y)))
      (G.carrier.inv_mem hG₁)
  · obtain ⟨⟨Z₀, hZ₀, hN₀⟩, -⟩ := hFactors n le_rfl 0 hRB.1 hRB.2.1
    obtain ⟨⟨Z₁, hZ₁, hN₁⟩, -⟩ := hFactors n le_rfl e (lat_add_smul hRB.1 _) hRB.2.2
    rw [hImg] at hZ₀
    rw [he] at hZ₁
    have hN := hLevels.2.2.1 n le_rfl d 0 hRB
    rw [hImg] at hN
    simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hN₀ hN₁ hN
    have hLink : V n d y = 1 := hRef.symm
    have hs₀ : C₁ * t ≤ 1 / 32 := by
      have hCap : ρ ≤ 1 / (32 * (C₁ + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have H := (le_div_iff₀ (by positivity : 0 < 32 * (C₁ + 1))).1 (htρ.trans hCap)
      nlinarith
    have hs₁ : 2 * t ≤ 1 / 32 := by
      have H := htρ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)) : ρ ≤ 1 / 64)
      linarith
    have H := order_vi (averaged S U n) (V n) X F.2 (t := t) (C₁ := C₁) hW hZ₀ hZ₁ hN₀ hN₁ hN hs₀ hs₁
      (by simp [hLink]) (by simp [hLink])
    simpa only [hLink, _root_.inv_one, mul_one] using H

end

end CoreLean.RetainedGauge
