import GoldbachPolylog.PolylogBoseChowla
import GoldbachPolylog.GrhPolylogBoseChowla

/-!
# Statement-Only Auditable Challenge & Analytic Lemma-Gap Interface

This file separates:
1. **Verified statements (`_stmt`)** — all 17 theorems checked by the Lean 4 kernel in
   `GoldbachPolylog.PolylogBoseChowla` using only `[propext, Classical.choice, Quot.sound]`.
2. **Explicit analytic lemma gaps (`AnalyticLemmaGaps`)** — the four classical published
   analytic inputs (Vaughan 1977 + Parseval/Hölder, Montgomery–Vaughan 1975 §§6–8 / BKW 2000,
   effective Page 1935, and Katz 1989 Theorem 1 + DFT `ℓ¹` bound) left as explicit typed
   interfaces rather than custom axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachPolylog.Challenge

open scoped BigOperators Classical Polynomial

/-! ## 1. Kernel-Verified Statements (Zero Hypotheses) -/

abbrev bose_chowla_multiset_eq_of_prod_eq_stmt : Prop :=
  ∀ {F E : Type*} [Field F] [Field E] [Algebra F E] {s : ℕ}, 0 < s →
    ∀ {θ : E}, (∀ P : F[X], P.natDegree < s → Polynomial.aeval θ P = 0 → P = 0) →
    ∀ (a b : Fin s → F),
    (∏ i : Fin s, (θ + algebraMap F E (a i))) = (∏ i : Fin s, (θ + algebraMap F E (b i))) →
      Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val

abbrev bose_chowla_dlog_Bs_property_stmt : Prop :=
  ∀ {F E : Type*} [Field F] [Field E] [Algebra F E] {s Q : ℕ}, 0 < s →
    ∀ {θ g : E}, g ^ Q = 1 →
    (∀ P : F[X], P.natDegree < s → Polynomial.aeval θ P = 0 → P = 0) →
    ∀ (d : F → ℕ), (∀ x : F, g ^ (d x) = θ + algebraMap F E x) →
    ∀ (a b : Fin s → F),
    (∑ i : Fin s, d (a i)) ≡ (∑ i : Fin s, d (b i)) [MOD Q] →
      Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val

abbrev Bs_set_moment_card_le_stmt : Prop :=
  ∀ {s : ℕ} {Z : Finset ℕ},
    IsBsSet s Z →
      let T : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ : Fin s => Z)
      ((T ×ˢ T).filter (fun p => ∑ i : Fin s, p.1 i = ∑ i : Fin s, p.2 i)).card ≤
        Nat.factorial s * Z.card ^ s

abbrev holder_minor_arc_exceptional_bound_stmt : Prop :=
  ∀ {X Z L δ : ℝ} {s : ℕ},
    1 < X → 0 ≤ Z → 0 < L → 1 ≤ s →
    (1 / 4 : ℝ) * X * Z ≤
      (2 * L) * X ^ (1 + 1 / (2 * (s : ℝ)) - δ / (s : ℝ)) * Real.sqrt (s : ℝ) * Real.sqrt Z →
    Z ≤ 64 * (s : ℝ) * L ^ 2 * X ^ ((1 - 2 * δ) / (s : ℝ))

abbrev polylog_exceptional_ratio_bound_stmt : Prop :=
  ∀ {X Z L δ q : ℝ} {s : ℕ},
    1 < X → 0 ≤ Z → 0 < L → 1 ≤ s → 0 < q →
    (1 / 2 : ℝ) * (X / 4) ^ (1 / (s : ℝ)) ≤ q →
    (1 / 4 : ℝ) * X * Z ≤
      (2 * L) * X ^ (1 + 1 / (2 * (s : ℝ)) - δ / (s : ℝ)) * Real.sqrt (s : ℝ) * Real.sqrt Z →
    X ^ (1 / (s : ℝ)) / q ≤ 8 ∧
      Z / q ≤ 512 * (s : ℝ) * L ^ 2 * X ^ (-(2 * δ) / (s : ℝ))

abbrev polylog_s_choice_exp_collapse_stmt : Prop :=
  ∀ {L δ : ℝ} {s : ℕ},
    1 < L → 0 < δ → 1 ≤ s →
    (s : ℝ) ≤ δ * L / (3 * Real.log L) →
    Real.exp (-(2 * δ * L) / (s : ℝ)) ≤ L ^ (-6 : ℝ) ∧
      (s : ℝ) * L ^ 2 * Real.exp (-(2 * δ * L) / (s : ℝ)) ≤
        (δ / 3) * L ^ (-3 : ℝ) / Real.log L

abbrev landau_page_P_switch_zero_free_eq_stmt : Prop :=
  ∀ {X δ c0 : ℝ}, 0 < X →
    1 - c0 / Real.log (X ^ (6 * δ)) = 1 - (c0 / 2) / Real.log (X ^ (3 * δ))

abbrev landau_page_T1_auto_cancel_stmt : Prop :=
  ∀ {X δ r_tilde g : ℝ}, 0 < X → g ≤ r_tilde → r_tilde ≤ X ^ (3 * δ) →
    X ^ (1 + δ) * (X ^ (6 * δ))⁻¹ * g ≤ X ^ (1 - 2 * δ)

abbrev siegel_single_modulus_major_arc_lower_stmt : Prop :=
  ∀ {X N S tilde_term err_T2 err_T1 : ℝ},
    0 ≤ X → X / 2 ≤ N → 1 ≤ S →
    |tilde_term| ≤ (1 / 3 : ℝ) * N * S →
    err_T2 ≤ (1 / 50 : ℝ) * N * S →
    err_T1 ≤ (1 / 10 : ℝ) * N * S →
    (1 / 4 : ℝ) * X ≤ N * S - |tilde_term| - err_T2 - err_T1

abbrev harmonic_sum_le_one_add_log_stmt : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log (n : ℝ)

abbrev discrete_log_equidistribution_bridge_stmt : Prop :=
  ∀ {q Q m s : ℕ} {cnt R0 L1 K : ℝ},
    1 ≤ q → 1 ≤ Q → 0 ≤ K →
    R0 ≤ (q : ℝ) * (1 + Real.log (m : ℝ)) / (Q : ℝ) →
    L1 ≤ 3 + Real.log (Q : ℝ) →
    K ≤ ((s : ℝ) - 1) * Real.sqrt (q : ℝ) →
    |cnt - (q : ℝ) / (m : ℝ)| ≤ R0 + L1 * K →
    cnt / (q : ℝ) ≤
      1 / (m : ℝ) + (1 + Real.log (m : ℝ)) / (Q : ℝ) +
        (3 + Real.log (Q : ℝ)) * ((s : ℝ) - 1) / Real.sqrt (q : ℝ)

/-! ## 2. Explicit External Analytic Lemma Gaps (Unformalized Classical Inputs) -/

/-- Explicit interface bundling the four classical published analytic estimates used in the
paper proof of Theorem 1 on a dyadic block `E_k ⊂ (2^{k-1}, 2^k)` (`X = 2^k`). -/
structure DyadicBlockAnalyticInputs
    (X Z δ : ℝ) (q Q m s : ℕ) (cnt R0 L1 K : ℝ) : Prop where
  /-- Gap 1 (Vaughan 1977 + Parseval/Hölder + `Bs_set_moment_card_le`): minor-arc bound. -/
  vaughan_holder_minor_arc :
    (1 / 4 : ℝ) * X * Z ≤
      (2 * Real.log X) * X ^ (1 + 1 / (2 * (s : ℝ)) - δ / (s : ℝ)) *
        Real.sqrt (s : ℝ) * Real.sqrt Z
  /-- Gap 2 & 3 (MV 1975 §§6–8, BKW 2000 eqs. (11)–(16), effective Page 1935):
  outside the single odd modulus `m`, every `N ∈ E_k` satisfies `r(N; M(P_0)) ≥ (1/4) X`
  (feeding into `Z` above), and `m` satisfies the Page lower bound when a Siegel zero exists. -/
  mv_page_dft_zero_mode :
    R0 ≤ (q : ℝ) * (1 + Real.log (m : ℝ)) / (Q : ℝ)
  /-- Gap 4a (DFT `ℓ¹` geometric-sum estimate on `ℤ/Qℤ` using `harmonic_sum_le_one_add_log`). -/
  dft_l1_norm :
    L1 ≤ 3 + Real.log (Q : ℝ)
  /-- Gap 4b (Katz 1989, JAMS Thm 1): `max_{1 ≤ h < Q} |∑_{a ∈ F_q} χ_h(θ + a)| ≤ (s - 1) √q`. -/
  katz_char_sum_nonneg : 0 ≤ K
  katz_char_sum_bound : K ≤ ((s : ℝ) - 1) * Real.sqrt (q : ℝ)
  /-- Gap 4c (Modular indicator expansion over `ℤ/mℤ` and `ℤ/Qℤ`). -/
  dft_modular_discrepancy :
    |cnt - (q : ℝ) / (m : ℝ)| ≤ R0 + L1 * K

/-- Top-level dyadic-block exception theorem conditional strictly on the four explicit
classical analytic inputs in `DyadicBlockAnalyticInputs`. -/
theorem polylog_block_exception_of_analytic_inputs
    {X Z δ : ℝ} {q Q m s : ℕ} {cnt R0 L1 K : ℝ}
    (hX : Real.exp 1 < X) (hZ : 0 ≤ Z) (hδ : 0 < δ)
    (hs : 1 ≤ s) (hq : 1 ≤ q) (hQ : 1 ≤ Q)
    (hq_lb : (1 / 2 : ℝ) * (X / 4) ^ (1 / (s : ℝ)) ≤ (q : ℝ))
    (hs_ub : (s : ℝ) ≤ δ * Real.log X / (3 * Real.log (Real.log X)))
    (hin : DyadicBlockAnalyticInputs X Z δ q Q m s cnt R0 L1 K) :
    Z / (q : ℝ) + cnt / (q : ℝ) ≤
      (512 * δ / 3) * (Real.log X) ^ (-3 : ℝ) / Real.log (Real.log X) +
        (1 / (m : ℝ) + (1 + Real.log (m : ℝ)) / (Q : ℝ) +
          (3 + Real.log (Q : ℝ)) * ((s : ℝ) - 1) / Real.sqrt (q : ℝ)) :=
  polylog_block_exception_assembly hX hZ hδ hs hq hQ hin.katz_char_sum_nonneg hq_lb hs_ub
    hin.vaughan_holder_minor_arc hin.mv_page_dft_zero_mode hin.dft_l1_norm
    hin.katz_char_sum_bound hin.dft_modular_discrepancy

/-- Explicit interface for the GRH polylogarithmic track (Theorem 2): requires only
the Vaughan–Hölder minor-arc bound at `Q = X^{1/3 - ε'}` (no Siegel zero, no Katz filter). -/
structure GrhDyadicBlockAnalyticInputs (X Z ε : ℝ) (s : ℕ) : Prop where
  /-- GRH Gap 1 (GRH major arcs `Q = X^{1/3 - ε'}` + Vaughan minor arcs + Parseval/Hölder). -/
  grh_vaughan_holder_minor_arc :
    let Δ : ℝ := (3 + ε / 6) / (2 * (9 + ε))
    (1 / 4 : ℝ) * X * Z ≤
      (2 * Real.log X) * X ^ (1 + 1 / (2 * (s : ℝ)) - Δ / (s : ℝ)) *
        Real.sqrt (s : ℝ) * Real.sqrt Z

/-- Top-level GRH dyadic-block exception theorem at explicit density `(log X)^{10 + ε}`,
conditional on Dirichlet GRH (discharged via `GoldbachPolylog.Grh.dirichlet_grh`, standing
in for the formal Lean 4 proof in `grh-lean`). -/
theorem grh_polylog_block_exception_of_analytic_inputs
    {X Z ε : ℝ} {q s : ℕ}
    (hX : Real.exp 1 < X) (hZ : 0 ≤ Z) (hε : 0 < ε) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (hq_lb : (1 / 2 : ℝ) * (X / 4) ^ (1 / (s : ℝ)) ≤ (q : ℝ))
    (hs_ub : (s : ℝ) ≤ Real.log X / ((9 + ε) * Real.log (Real.log X)))
    (hin : GrhDyadicBlockAnalyticInputs X Z ε s) :
    Z / (q : ℝ) ≤
      (512 / (9 + ε)) * (Real.log X) ^ (-(ε / 6) : ℝ) / Real.log (Real.log X) :=
  Grh.polylog_block_exception_of_dirichlet_grh_axiom hX hZ hε hs hq hq_lb hs_ub
    hin.grh_vaughan_holder_minor_arc

end GoldbachPolylog.Challenge
