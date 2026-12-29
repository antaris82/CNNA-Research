# CNNA Research · Manuskriptprüfung seit R2

**29. Dezember 2026 · Vorschlag zur unabhängigen Prüfung durch Claude oder Dot.** Maßgeblich ist der [Hauptzweigvergleich](https://github.com/antaris82/CNNA-Research/compare/0ce7e2660cc039ca4e8e85c3fb34525fda776fbe...d78726ea42cc091791aaee126b2063b10414bc37) von `0ce7e2660cc039ca4e8e85c3fb34525fda776fbe` exklusiv bis `d78726ea42cc091791aaee126b2063b10414bc37` einschließlich. Letzter erfasster Publikationszeitpunkt 29.12.2026 um 06:00:07 MEZ. Das ist der Zeitpunkt der Veröffentlichung der Charge. Ein Commit kann vorher verfasst worden sein.

| Priorität | Was ändern? | Nachweis und redaktioneller Text |
|---|---|---|
| 1 · E | In D.3 den neuen Häufigkeitssatz und die verbleibende Trennung einzeln ausweisen. In §§5.3 und 8 zwei finanzierte Kontakte, die Speichergegenprobe und den fehlenden gemeinsamen Klickmechanismus aufnehmen. §6.4 um die Nachbartabelle ergänzen. | [Abschnittsprüfung](Paper_E.md) · [englischer Änderungsvorschlag](E.patch) |
| 2 · A | H2 und H6 präziser trennen. Die bereits vorhandene Händigkeit um die eindeutige Rückgewinnung des Winkelwerts ergänzen. Das gemeinsame J am Register eingrenzen. | [Abschnittsprüfung](Paper_A.md) · [englische Einfügungen](A_insertions.md) |
| 3 · D1 | CL-188 als Erklärung der Multiplizität anschließen. Für Tiefe zwei eine schärfere Fehlerklammer herleiten und den falschen Vorzeichenbefund bei $X=101$ illustrieren. | [Abschnittsprüfung](Paper_D1.md) · [englischer Änderungsvorschlag](D1.patch) |
| B, C, D2, F, G, H, Z | Logische Kosten, Trägerwechsel, Energie, Uhren und Nachweise den zuständigen Texten zuordnen. | [Fachliche Einordnung](Weitere_Paper.md) · [Redaktionsdaten](routes.tsv) |

## Was sich in der Datenbank verändert hat

| Status des Gesamtbestands | 24.12. | 29.12. | Davon im Vergleich berührt, heutiger Status |
|---|---:|---:|---:|
| Geschlossen | 170 | 214 | 44 |
| Kandidat akzeptiert | 14 | 26 | 26 |
| Teilweise bearbeitet | 15 | 19 | 10 |
| In Arbeit | 1 | 1 | 1 |
| Integration blockiert | 1 | 0 | 0 |
| Offen | 166 | 154 | 10 |
| Gesamt | 367 | 414 | 91 |

44 Abschlüsse umfassen 38 fachliche Integrationen, die optionalen Werkzeuge CL-322 und 323 sowie die vier Glossarabschlüsse CL-334–337. 25 weitere Glossarblätter wurden akzeptiert. Der weitere akzeptierte Kandidat betrifft den Nachfolgertransport. Für beide Endstände ergeben sich null Konflikte, jeweils 132 freigegebene Profile und 54 ausstehende Papierneubewertungen. Die 47 zusätzlichen Aufgaben und die 44 Abschlüsse sind verschiedene Mengen.

- [Statusübergänge](transitions.tsv) wurden aus zwei neu aufgebauten Katalogen ermittelt. Die 91 IDs stimmen genau mit der unabhängig aus den Pfaden und Ereignissen gebildeten Menge überein.
- [Redaktionszuordnung](routes.tsv) enthält je ID eine Hauptzuordnung, eine Prüffrage, Querverweise, Faden, aktuelle Quelle samt Hash und Belegpfade. 85 IDs haben eine Zeile in `proof_obligations`. Zwei Prozesseinträge und vier Forschungskennungen sind über `_review_changes` angebunden. Keine der 91 IDs hat an diesem Stichtag eine direkte Zeile in `_review_paper_obligations`. Die vorgeschlagenen Zuordnungen sind daher ausdrücklich eine eigene, lesbare Redaktionsschicht. In den Integrationsbelegen angeführte Profile liefern Kontext.
- [Prüfanleitung](Pruefung.md) erklärt die Wiederholung am exakten Stand. Die Sicht `editorial` erschließt auch die Querverweise. Die exportierbare Prüfdatenbank verknüpft die 6.277 neuen Deklarationen mit dem jeweiligen Wortlaut, Quellpfad und den Typ- und Werthashes.

## Was „alle Neuerungen“ hier umfasst

Die 213 Commits betreffen 9.175 verschiedene Pfade, davon 9.169 zusätzliche und sechs geänderte Dateien. Die Steuerhistorie ordnet sie 166 veröffentlichten Chargen und einem Wartungscommit zu. Von den Chargen tragen 149 `EVENT_ONLY_PASS` und 17 `STATIC_PASS_ONLY`. Eine abgebrochene Charge wurde nicht mitgezählt. [Die Wartung](https://github.com/antaris82/CNNA-Research/commit/32a653f0) ändert die begrenzte Zusammenführung über eine additive Registrierung hinweg. Sie ist kein mathematischer Nachweis.

Die Änderungsmenge umfasst 398 Workflowereignisse und 14 Katalogergänzungen, die Migrationen 0024–0033, die Anpassungen von Lake und Exporter, Kandidaten, Belege und Berichte. 88 Manifeste mit 7.361 Dateibindungen und 69 Integrationsbelege mit 1.724 Hashbindungen wurden nachgerechnet. Eine Datei kann mehreren Prüfbindungen unterliegen. Die ergänzende Studie zur Born-Reduktion wird in H gesondert behandelt. Die Werkzeuge gehören nach Z. Offene Kennungen und ältere Versuche erhalten keine neue Freigabe durch bloße Aufnahme.

A und D1 sind ergänzende Manuskriptstände außerhalb dieses Hauptzweigvergleichs. In A wurde die englische Einzelfassung vom 29.12. verwendet, in D1 der öffentliche Prüfstand `f25b0075`. Bei E gilt die historische [Edition R2](https://github.com/antaris82/CNNA-Research/tree/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype). Sonstige unveröffentlichte Arbeitskopien und beliebige Nebenäste sind keine neuen Ergebnisse auf `main`.

## Gewünschte Gegenprüfung

1. **A.** Vorzeichen bei Umkehr der Abgriffreihenfolge, Träger des Kommutatorquadrats, kleinere Wurzel und Konditionierung an fast parallelen Abgriffen prüfen.
2. **D1.** Teleskopprodukt, leere Auswahl, Vorzeichen bei Tiefe acht und neun sowie Grenzen des bestehenden Lean-Satzes nachrechnen.
3. **E.** `full_orbit_rate` gegen `conditional_real_mean_rate` lesen. Den nullten Wartetakt separat zählen. Für den zweiten Eingang unmittelbar vor Rückkehr und Tausch messen. Den H17-Fahrplan vom gesonderten Empfänger trennen.
4. **Datenbank.** Stichproben CL-188, CL-301, CL-324, beide Versuche CL-327, CL-331 und CL-333 vom Vorschlag zur Quelle zurückverfolgen. Die Unabhängigkeitsregeln des Projekts für formale Entscheidungen bleiben maßgeblich.

Dies ist eine redaktionelle Vorlage. Sie enthält keine Annahme im Namen eines anderen Akteurs, keine neue formale Beweispflicht, keine Änderung an `paper_scope.json` und keine Freigabe für eine neue Ausgabe.
