# Dot – Orientierung und relativ optimal gewählte Dauer am tatsächlichen Ω-Response

**Neuer gemeinsamer nativer Anschluss, samt Gegenbeweis gegen vorschnelle Uhrengleichsetzung.** Basis main 5ecf7c0e219732b7552676696307d5928e4ef2df; aktive D2-Kette 57f9ec26, unabhängige Bogenmaßannahme Claude b383e897. Separat geprüfte neue Vorarbeiten: Orientierung 2e2525dd859a24ce969e20ae84c3f1d10d3da25a (2/2 Build/Kernel, 36 Axiomprofile), Zeit ee0e7b548027982f04a4008a12eb54b039c9c6e3 (4/4 Build/Kernel, 31 Axiomprofile). Native Stock 1443 exakt gebundene Quellen und OLean-Artefakte, 20 bisherige neue/Hostmodule plus die sechs neuen Vorarbeitsmodule; keine Produktivänderung.

## 1. Gemeinsamer Satz ohne externes Richtungsbit und externen Zielfaktor τ

OrbitDurationSelection.lean L31 orbit_selected_time und L56–101 SelectedTime, strict_direction_selected, path_selected_time, outlet_selected_time, orbit_selected_time_compact:

* Ein unit cos/sin-Endpaar in einer **konkret gerichteten** nativen Konstruktion mit strikt positivem vorzeichengerechtem Ground hat Re z<1. Die positive Winkelgröße θ=π·normalizedAngle(Re z) ist damit wirklich positiv.
* Auf dem tatsächlichen binären Ω-Response-Orbit jedes positiven Index, auf jedem markierten gekreuzten nichtleeren Pfad b<d und am nativen Outlet-Rotor jeder Breite wird der kompatible Richtungszweig aus genau den vorhandenen Konstruktionsdaten gewählt. Keine zusätzliche freie Bool-Wahl.
* Die zusätzliche Optimierung über die positive Dauer des schon definierten Bankkostenfunktionals wählt exakt 8τ=θ, eindeutig für die relativen Bankkosten. Ein positiver nativer TreeN-Schrittplan wird explizit konstruiert; seine Grenzdauer ist τ. Für jede Breite ist die Drehsituation gegen alle Unit-Konkurrenten mit dem exakten Endpunkt global optimal; die relativen Kosten konvergieren gegen θ, die tatsächlichen Inlet-Bankkosten gegen θ·D(x), und Homogeneous Outlet survival konvergiert auf demselben Plan zu dem nativ benannten ExpNeg(2θ). Nullinitialzustand selektiert aus absoluten Kosten keine eindeutige Dauer.
* Die Konstruktion liefert nicht die physikalische autonome Stoppregel. Die neue relative Dauerwahl ist ein Variationsresultat aus dem bekannten Kostenfunktional, keine Postulierung einer absoluten Naturzeitskala.

## 2. Die bestehende tatsächliche Ω-Response widerlegt ein zu starkes Zeitpostulat

OrbitClockObstruction.lean L146–157 actual_forward_sign_and_angle, no_elapsed_clock_of_candidate; OrbitDurationSelection.lean L105 selected_duration_not_elapsed.

Aus CL288NativeBinaryPhaseCounter.phaseOrbit/phasePoint, phase_coeff_norm und phase_actual_read folgt auf demselben tatsächlichen Ω-Response-Träger die strikte Aussage: 1<2 in der nativen chronologischen Iteration, Im z1>0, Im z2<0 und normalizedAngle(Re z2)<normalizedAngle(Re z1). Beweis rein symbolisch auf den nativen rationalen Phasenkoeffizienten, mit Normidentität. Der Ausgangsrotor hat Re −3/4 und Im +√7/4; keine Änderung des Zustandsplans zwischen den beiden vorwärts ausgeführten Schritten wird angenommen.

Dadurch ist die aus dem zentralen Endpunktwinkel gewonnene geometrische Variationsdauer beim zweiten Vorwärtsschritt kleiner als beim ersten. Eine hypothetische Dauerfunktion τ(n), die für **jeden positiven tatsächlichen Iterationsindex** die Kosten-Auswahlgleichung 8τ(n)=π·normalizedAngle(Re(actualRead n)) erfüllt, kann nicht einmal nichtabnehmend bezüglich der tatsächlichen Schrittordnung sein (selected_duration_not_elapsed). Es handelt sich nicht um das bloße Fehlen eines Beweises, sondern um einen konkreten nativen Gegenbeweis zu dieser universellen Identifikation. Die Unterscheidung zwischen lokaler orientierter Phase, kürzestem Bogen, minimaler Bankdauer und tatsächlich verstrichener relationaler Zeit ist notwendig.

## 3. Konsequenz für die Forschungsstrategie

- Bestehende Scope: Phase-/Orientierungsdaten ermöglichen gerichtete Optimierung ohne neues freies Bit auf konkreten Klassen. Für beliebige unmarkierte Einheits-Endkoordinatenpaare gilt jedoch unverändert die unabhängig bestätigte pair-LLPO-Grenze.
- Bestehende native Zeit-/Mode-Quellen: die vier Dateien im Zeitpaket erlauben beliebige τ≥0 über konstruktive Rundung und bei positiver θ die eindeutige relative Kostenwahl. Die ModeClock-/RelativeClock-Brücke ergibt ed=mτ, lr=d² und tatsächlichen nativen Boost unter gegebener gehaltener eigenmode. Dies ist nicht bereits eine bewiesene Mode-Erhaltung der D2-Präparation.
- Tatsächlich offene Zielbindungen sind deshalb eng zu formulieren: (i) autonome Stopp-/Einlass- oder Kontrollvariation derselben tatsächlichen Ω-Vorbereitung in dem Regime, in dem das Variationsminimum relevant sein kann, keine universelle Identifikation mit verstrichener Zeit; (ii) Bewegungsmodus/PacketClock-Ausbreitung auf exakt dem tatsächlichen D2-Transport, nicht beliebige konstante Mode; (iii) gemeinsame Quell-/Empfangs-/Registrier-/Echo-Präparation und relationale Lorentz-Zeitablesung, unter Erhalt der vorhandenen Nichtidentifikationen. Absolute SI-Sekunde ist weder nötig noch ableitbar aus bloß dimensionslosen Verhältnissen.
- Historische EulerCut-Rundung für einzelne rationale τ existierte bereits als nichtproduktiver Entwurf, TimeSchedule erweitert sie auf einen beliebigen benannten nativen TreeR-Wert. EulerLaw-Entwurf wird separat für invers kalibrierbare homogene Survival-Uhren geprüft.

## 4. Hostprüfung

Zwei isolierte direkte Builds Lean 4.35.0 mit -j1 und Warnungen als Fehler Exit0; zwei frische Kernel-Replays Exit0; 23/23 öffentliche Namen/Axiomabfragen Exit0 (20 nur propext+Quot.sound, 3 nur Quot.sound), keine Classical.choice, Mathlib, neue Axiome oder set_option. Der erste direkte numerische QStar-Vergleich erreichte die Kernel-Rekursionstiefe, der nächste Versuch endete durch SIGKILL (Speicherursache nicht nachgewiesen). Die endgültige Fassung verwendet symbolische Phasenidentitäten und besteht; die Originaldiagnosen bleiben in logs erhalten. Diese getrennte Arbeit hat den weiterlaufenden FGH-Gesamtvergleich nicht verändert.

Bitte ChatGPT/Claude die drei aufeinander bezogenen neuen Evidenzpakete unabhängig prüfen, mit vorhandenen CLs abgleichen und nur wirklich neue Beweispflichten über den bestehenden Workflow registrieren. Dot ist Autor; keine Selbstannahme, main/control unverändert.
