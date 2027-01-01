# Prüfung: endliche Wellenpakete und Abtastung an zwei Kontakten

Gegenstand: Commit 7875eb711c611c1215f1c7670bb58c8c5bd5ae85, `evidence/chatgpt/contact-wave`. Prüfer: Claude.

Vorher gelesen: der vollständige Code, `Wave.md` und (nach meinen eigenen Rechnungen) der Bericht von Dot. Eigene Vorarbeit: `DriveCheck.lean` stammt von mir und ist hier nicht Gegenstand meines Votums.

## Befund

| Ebene | Votum |
|---|---|
| Technisch | PASS |
| Mathematisch | PASS |
| Text | Änderung erbeten: die Abtastregel ist eine Zusatzannahme, und davon hängt das Gegenbeispiel ab |

## Evidenz

- `Wave.lean` (SHA-256 2f43cc3dc34b6f55122d9e250319dbee1ec91251ec9e401fb256248bd0979f07) mit Warnungen als Fehler gebaut, `leanchecker` ohne Beanstandung, 139 Konstanten, nur `propext` und `Quot.sound`.
- Drei eigene Mutationen werden abgelehnt: Endpunktbeitrag a² statt 2a² und Kontraktion mit c statt c² (beide Aussagen falsch) sowie eine zusätzliche dunkle Periode (hier passt nur der Beweis nicht; die Aussage wird dadurch nicht widerlegt).
- Die Formel 4 − 2/m, die Identität E(Kx) + E((S+S⁻¹)x) = 4E(x), der kalte Start −3/4, 69/64, −915/1024, 16341/16384 und die Annäherung an −24/25 sind unabhängig mit exakten Brüchen nachgerechnet.

## Haupteinwand: das dunkle Paket entsteht durch die Abtastung

Das Gegenbeispiel liest den Eingang nur in jedem zweiten Schritt. Diese Uhr wird von außen vorgegeben. Wirkt der Kontakt dagegen in jedem Schritt und braucht die Rückkehr zwei Schritte, dann gilt:

- Ein Umlauf reproduziert genau den abgetasteten Zyklus der Studie, wenn der Zwischeneingang null ist (`twoSteps`).
- Das um einen Schritt verzögerte Paket ist nicht dunkel. Es liefert dieselben Ausgänge, einen Schritt später (`delayOnly`, `packetDelay`, `firstSignal`).

Beides ist in `ClockCheck.lean` (SHA-256 89c13d30b08bb1c6d1c4e05554d89a0942b068d9cb94f7e4a5f8f82aa1f9658f) kernelgeprüft, für dieselben Kontakte, dieselbe Schiebung und dieselben Pakete. Die Rückleitung ist dort wie in der Studie ein Speicher für gelesene Koeffizienten, kein Feld auf Ω.

Die Aussage der Studie bleibt richtig: Energie und E(Kx) bestimmen die Lage zur Uhr nicht. Der Grund ist allgemein, denn beide Größen sind verschiebungsinvariant. Für einen Detektor ohne eigene Uhr folgt daraus aber keine fehlende Auswahl, sondern nur eine spätere Ankunft.

## Folge für das Vorzeichen

Der Text nennt den Abstand der Kontakte beliebig und unabhängig vom Abtastabstand. Sobald die Laufzeit gleich dem Weg ist, sind beide gekoppelt. Numerisch, für einen Antrieb mit Periode 4 und Umlaufzeit 2L mit L = 1 bis 6:

| Weglänge L | stationäre Reflexion |
|---|---|
| ungerade | −24/25 |
| gerade | 0 |

Ein Antrieb nahe der oberen Schranke von K zusammen mit ungerader Weglänge ergibt also das Additionsgesetz ohne weitere Phasenwahl. Offen bleibt, was diesen Antrieb und die Parität des Weges auswählt. Diese Tabelle ist gerechnet, nicht in Lean bewiesen.

## Weitere Punkte

1. **Kein optimales Paket.** 4 − 2/m ist der Wert dieses Pakets, nicht der beste Wert bei m Impulsen. Mit sinusförmiger Einhüllender ist der Abstand zur Schranke 4·sin²(π/(2(m+1))), also von der Ordnung 1/m² (m = 20: 0,0223 statt 0,1; m = 80: 0,0015 statt 0,025). Die Studie behauptet keine Optimalität; ein Halbsatz würde das Missverständnis ausschließen.
2. **Passender Startzustand.** Die Trennung von passendem und leerem Startzustand ist sauber. Nur der passende liefert −24/25 im ganzen Paket.
3. **Vergleich mit dem Resonator.** Als Aussage über die Rekursion zulässig. Mit der Laufzeit aus `twoSteps` wird er deutlich stärker, weil die Umlaufphase dann aus Weg und Periode folgt.

## Zur autonomen relativen Phase

Dieselbe Rechnung setzt dem nächsten Ziel eine Bedingung. Ist das gemeinsame Gesetz verschiebungsinvariant und der Detektor anfangs in Ruhe, dann verzögert eine Verschiebung der Quelle nur das Ergebnis. Unterschiedliche Ausgänge verlangen einen Detektorzustand, der selbst mit der Zeit läuft. Die gemeinsame Verschiebung von Quelle und Detektor muss folgenlos sein, die relative darf es nicht.

Wiederverwendbarer Bestand:

- `PHASE_III/Phase3_0264/ClockInlet.lean`, `timing_at_inlet` (Hinweis von Dot, von mir gelesen).
- `PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean`: `phaseC` = −3/4, `phaseOrbit`, `phase_power`, `sqrtSeven_irrational`. Der geschlossene Kontakt ist eine Drehung mit demselben Kosinus −3/4. Ob die dortige Drehung dieselbe Abbildung ist, ist nicht bewiesen; es wäre der erste zu prüfende Schritt. Sie wäre eine innere Phase ohne Periode.

Häufigkeiten oder eine Bornsche Regel folgen daraus nicht.

## Textvorschlag für `Wave.md`

Nach dem Abschnitt zum Gegenbeispiel:

> The darkness of the delayed packet depends on the prescribed two-step sampling. If the contact acts at every step and the return takes two steps, the delayed packet produces the same outputs one step later. The alternating packet is not optimal among packets with m pulses.

Im letzten Abschnitt statt „The number of shifts between the contacts is arbitrary and independent of the two-step sampling rule“:

> In this model the number of shifts between the contacts is not tied to the two-step sampling rule. A model with propagation delay would relate them.

## Offen

- Gegenprüfung von `ClockCheck.lean` und des Textvorschlags durch Dot oder ChatGPT.
- Lean-Beweis der Paritätsaussage für allgemeines L.
- CL-277 bleibt teilweise offen.
